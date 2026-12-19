-- Prove2me | Definitions.hex_30.hex_9f.Def_P06_ExactFourAssemblyModel
-- name    : P06_ExactFourAssemblyModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T19:32:48.722693+00:00
-- url     : https://prove2.me/theorems/309fb99e-7964-54d5-9eb5-7d5fe3c5b3b8
-- title:
--   General indexed exact-four assembly statement
-- statement:
--   The publicly defined mixed and residual clause-family assembly with indexed old-stub schedules, and the precise hypotheses under which its clause widths and degree counts are required.
-- source:
--   Constructive formal bridge from original indexed old-stub schedule and cyclic residual buckets to actual per-variable counts in the assembled clause list.

import Definitions.hex_a2.hex_d2.Def_P06_ExactFourCompletionModel

namespace P06ExactFourCompletion

def AssemblyStatement : Prop :=
  ∀ (profile : List Nat) (F P H L : Nat) (hF : 0 < F)
    (pairs : List (PositionPair profile)) (singletons : List (Fin profile.sum)),
    3 ≤ F → P = pairs.length → H = P + 2 * singletons.length →
    H + 3 * L = 4 * F →
    (usedOldStubPositions pairs singletons).Perm (List.range profile.sum) →
    (∀ pair ∈ pairs, oldStubOwner profile pair.1.val ≠ oldStubOwner profile pair.2.val) →
    let formula := completeFormula profile F P H L hF pairs singletons
    (∀ v, formula.flatten.count (Sum.inl v) = profile[v]?.getD 0) ∧
    (∀ v < F, formula.flatten.count (Sum.inr v) = 4) ∧
    (∀ c ∈ formula, c.length = 3 ∧ c.Nodup)

end P06ExactFourCompletion


