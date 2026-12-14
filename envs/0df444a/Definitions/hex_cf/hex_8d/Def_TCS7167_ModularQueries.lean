-- Prove2me | Definitions.hex_cf.hex_8d.Def_TCS7167_ModularQueries
-- name    : TCS7167_ModularQueries
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:07:21.615152+00:00
-- url     : https://prove2.me/theorems/cf8ddfc8-6d6a-5af2-9a1b-f3875141823b
-- title:
--   Adaptive modular measurements of public planted subset-sum weights
-- statement:
--   Each query obtains one full modular linear combination of the weights. Its coefficients may depend on the target and all previous replies. UsesQueries asks that for each random tape the actual decoded Atlas output is a function of the target and a q-query transcript.
-- source:
--   Finite-group and adaptive-query analysis of the exact public Atlas game TCS7167PackedSubsetSum.planted_hard (608e80d0-7743-5aa9-9a7f-7b92361aad41). The matching construction uses the modular subset-sum collision argument, cf. Impagliazzo and Naor, Efficient Cryptographic Schemes Provably as Secure as Subset Sum, section 1.1, https://www.wisdom.weizmann.ac.il/~naor/PAPERS/subset.pdf. The adaptive-query theorem is derived here.

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum

namespace TCS7167LinearObservations
open Atlas500.B TCS7167PackedSubsetSum

abbrev R (m : ℕ) := ZMod (2^m)
abbrev W (n m : ℕ) := Fin n → R m
variable {n m q : ℕ}

/-- Each observation is a modular additive measurement of the whole weight
vector. The target and every previous answer can determine the next query. -/
inductive Policy (n m : ℕ) : ℕ → Type
  | done : Policy n m 0
  | ask {q : ℕ} (read : W n m →+ R m) (next : R m → Policy n m q) : Policy n m (q+1)

def Policy.trace : {q : ℕ} → Policy n m q → W n m → W q m
  | _, .done, _ => 0
  | _, .ask read next, a => Fin.cons (read a) ((next (read a)).trace a)

noncomputable def challenge (N : ℕ) (a : Weights (level N)) (t : Residue (level N)) : Word :=
  tuple [unary N, output N a t, []]

/-- For each random tape of the prescribed length, the selector returned by
the Atlas sampler factors through q adaptive modular observations. The full
target is available at every stage. -/
def UsesQueries (S : Sampler Word Word) (N q : ℕ) : Prop :=
  ∀ r : Word, r.length = randLen S id (challenge N 0 0) →
    ∃ (p : Residue (level N) → Policy (items (level N)) (width (level N)) q)
      (decode : Residue (level N) → W q (width (level N)) → Plant (level N)),
      ∀ a t, guess N (S.sample (challenge N a t) r) = decode t ((p t).trace a)

end TCS7167LinearObservations


