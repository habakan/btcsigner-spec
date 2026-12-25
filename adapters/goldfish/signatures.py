"""Checks each PSBT Goldfish signed (GOLDFISH_SIGNED, review.cpp) with embit: the transaction is the one it was given,
and every input carries our signature, SIGHASH_ALL, valid over that input's script and amount.
Usage: python signatures.py <file>"""
import sys

from embit import bip32, bip39, ec, script
from embit.psbt import PSBT

root = bip32.HDKey.from_seed(bip39.mnemonic_to_seed("abandon " * 11 + "about"))
FP = root.my_fingerprint
n = bad = inputs = 0
for line in open(sys.argv[1]):
    before, after = (PSBT.from_string(x) for x in line.split()[1:])
    n += 1
    ok = before.tx.serialize() == after.tx.serialize() and len(before.inputs) == len(after.inputs)
    for i, inp in enumerate(before.inputs):
        prev = inp.non_witness_utxo
        out = prev.vout[before.tx.vin[i].vout] if prev else inp.witness_utxo
        ours = [pub for pub, d in inp.bip32_derivations.items() if d.fingerprint == FP
                and root.derive(d.derivation).get_public_key() == pub]
        sigs = after.inputs[i].partial_sigs
        ok = ok and len(ours) > 0
        for pub in ours:
            sig = sigs.get(pub)
            code = inp.witness_script or script.p2pkh(pub)
            digest = before.tx.sighash_segwit(i, code, out.value)
            ok = ok and sig is not None and sig[-1] == 1 and pub.verify(ec.Signature.parse(sig[:-1]), digest)
            inputs += 1
    if not ok:
        bad += 1
        print("BAD", line[:200])
print(f"{n} signed PSBTs, {inputs} signatures of ours, {bad} bad")
sys.exit(1 if bad or not n else 0)
