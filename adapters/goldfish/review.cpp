// Goldfish's review and signing of a PSBT, one JSON request per line on stdin and one verdict per line on
// stdout (compare.mjs), around the firmware's own psbt_load() and psbt_sign(). With GOLDFISH_SIGNED set, each
// signed PSBT is appended there beside the one it came from, for signatures.py.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <string>
#include <vector>
#include <wally_bip39.h>
#include <wally_core.h>
#include "multisig.h"
#include "psbt_review.h"
#include "ur.h"
#include "wallet.h"

static const char *const ERRORS[] = {"OK", "PARSE_FAILED", "NOT_OUR_SEED", "NO_FINGERPRINT", "UNSUPPORTED", "SIGHASH",
    "TOO_MANY_OUTPUTS", "TOO_BIG", "MISSING_AMOUNTS", "SUSPICIOUS", "NEEDS_DESCRIPTOR", "WRONG_WALLET", "MIXED_NETWORK",
    "NO_PREVIOUS_TX", "OTHER_ACCOUNT", "NO_ADDRESS", "UNKNOWN_ADDRESS"};
static_assert(sizeof(ERRORS) / sizeof(*ERRORS) == PSBT_UNKNOWN_ADDRESS + 1, "an error was added");

/** The string value of `key`; requests hold no escapes. Empty for null */
static std::string field(const std::string &line, const char *key) {
    size_t at = line.find("\"" + std::string(key) + "\":\"");
    if (at == std::string::npos) return "";
    at += strlen(key) + 4;
    return line.substr(at, line.find('"', at) - at);
}

int main() {
    if (wally_init(0) != WALLY_OK) return 1;
    SeedEntropy e = {};
    if (bip39_mnemonic_to_bytes(nullptr, "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about",
                                e.bytes, sizeof(e.bytes), &e.len) != WALLY_OK || !wallet_load(e)) return 1;
    FILE *log = getenv("GOLDFISH_SIGNED") ? fopen(getenv("GOLDFISH_SIGNED"), "a") : nullptr;
    std::string loaded;
    char *buf = nullptr;
    size_t cap = 0;
    while (getline(&buf, &cap, stdin) > 0) {
        const std::string line = buf, b64 = field(line, "psbt"), descriptor = field(line, "descriptor");
        if (descriptor != loaded) {
            multisig_clear();
            if (!descriptor.empty() && multisig_load(descriptor.c_str(), descriptor.size()) != MS_OK) {
                fprintf(stderr, "the descriptor did not load\n");
                return 1;
            }
            loaded = descriptor;
        }
        std::vector<uint8_t> raw(b64.size() + 1), out(b64.size() + 65536);
        size_t n = 0;
        if (wally_base64_to_bytes(b64.c_str(), 0, raw.data(), raw.size(), &n) != WALLY_OK) return 1;
        raw.resize(n);
        raw.shrink_to_fit();   // so ASan sees a read past the PSBT
        PsbtReview r;
        const PsbtError err = n > UR_MAX_MESSAGE ? PSBT_TOO_BIG : psbt_load(raw.data(), n, &r);
        if (err != PSBT_OK) {
            printf("{\"error\":\"%s\"}\n", ERRORS[err]);
        } else {
            const int sigs = psbt_sign();
            const size_t m = sigs > 0 ? psbt_serialize(out.data(), out.size()) : 0;
            if (sigs != r.n_inputs || !m) {
                printf("{\"error\":\"sign\",\"detail\":\"signed %d of %d\"}\n", sigs, r.n_inputs);
            } else {
                std::string ours, addresses, warnings;
                if (r.fee_level != FEE_OK) warnings += "\"high fee\"";
                bool far = false;
                for (int i = 0; i < r.n_outputs; i++) {
                    const PsbtOutput &o = r.outputs[i];
                    far = far || o.far;
                    const std::string at = "{\"index\":" + std::to_string(i);
                    if (o.is_change || o.is_self) ours += (ours.empty() ? "" : ",") + at + ",\"verified\":true}";
                    addresses += (i ? "," : "") + at + ",\"address\":\"" + o.address + "\"}";
                }
                if (far) warnings += std::string(warnings.empty() ? "" : ",") + "\"far address\"";
                printf("{\"ok\":{\"input\":\"%llu\",\"spend\":\"%llu\",\"change\":\"%llu\",\"fee\":\"%llu\",\"outputs\":[%s],"
                       "\"warnings\":[%s],\"addresses\":[%s]}}\n", (unsigned long long)r.input_total, (unsigned long long)r.spend,
                       (unsigned long long)(r.change + r.self), (unsigned long long)r.fee, ours.c_str(), warnings.c_str(), addresses.c_str());
                if (log) {
                    char *s = nullptr;
                    if (wally_base64_from_bytes(out.data(), m, 0, &s) != WALLY_OK) return 1;
                    fprintf(log, "%s %s %s\n", descriptor.empty() ? "-" : descriptor.c_str(), b64.c_str(), s);
                    wally_free_string(s);
                }
            }
        }
        psbt_clear();
        fflush(stdout);
    }
    free(buf);
    if (log) fclose(log);
    return 0;
}
