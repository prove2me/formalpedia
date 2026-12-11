-- Prove2me | solution 1 for HigherDimSparseRulers.anchor_cube_repair_1d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:41:00.47446+00:00
-- url     : https://prove2.me/submissions/1195f8d9-72aa-45b8-a1b8-10cd722459dd

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (v l r : Nat) (hl : 0 < l) (hr : r < v) :
    ∃ q w : Nat, q ≤ v / l ∧ w < l ∧
      q * l ≤ v - 1 ∧ w + r = v - 1 - q * l := by
  let z := v - 1 - r
  let q := z / l
  let w := z % l
  refine ⟨q, w, ?_, Nat.mod_lt z hl, ?_, ?_⟩
  · exact Nat.div_le_div_right (by omega)
  · have hmul : q * l ≤ z := Nat.div_mul_le_self z l
    omega
  · have hdiv := Nat.div_add_mod z l
    have hmul : q * l + w = z := by
      dsimp [q, w]
      rw [Nat.mul_comm]
      exact hdiv
    omega
