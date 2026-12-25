// Goldfish against the Lean model. Usage: node adapters/goldfish.mjs [cases per vector] [seed]
import { compare, root } from "./compare.mjs";
import { WALLETS } from "./model.mjs";

await compare({
  name: "Goldfish",
  command: process.env.GOLDFISH_REVIEW ?? `${root}build/goldfish-review`,
  args: [],
  configs: [
    { name: "single-sig, no descriptor", wallet: null, request: { descriptor: null } },
    { name: "multisig, wallet descriptor loaded", wallet: WALLETS.ours, request: { descriptor: WALLETS.ours.descriptor } },
    { name: "multisig, another wallet's descriptor loaded", wallet: WALLETS.other, request: { descriptor: WALLETS.other.descriptor } },
  ],
});
