-- Prove2me | solution 1 for PauliWeylQuantumRicci.ancilla_1q_strict_drop
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:12:15.284126+00:00
-- url     : https://prove2.me/submissions/f37899ed-5c37-4711-90d7-aa9d6c40a8ce

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
import Theorems.hex_49.hex_48.Thm_PauliWeylQuantumRicci_ancilla_1q_explicit_witness_identity
import Theorems.hex_b3.hex_84.Thm_PauliWeylQuantumRicci_int_sq_nonneg

open PauliWeylQuantumRicci

theorem solution (w1 w2 w3 : Int)
    (hw12 : w2 ≤ w1) (hw2 : 0 < w2) (hw3 : 0 < w3) :
    let K := w1 * (w1 - w2 + w3)
    let b := K + 2 * w2 * w3
    let c := K
    0 < ancillaA1 w1 w2 w3 b c ∧
    ancillaB1 w1 w2 w3 b c < 2 * (w2 + w3) * ancillaA1 w1 w2 w3 b c := by
  dsimp only
  have hw1 : 0 < w1 := by omega
  have hdiff : 0 < w1 - w2 + w3 := by omega
  have hK : 0 < w1 * (w1 - w2 + w3) := Int.mul_pos hw1 hdiff
  have hw23 : 0 < w2 * w3 := Int.mul_pos hw2 hw3
  have hb : 0 < w1 * (w1 - w2 + w3) + 2 * w2 * w3 := by grind
  constructor
  · unfold ancillaA1
    have t1 : 0 ≤ w1 * ((w1 * (w1 - w2 + w3) + 2 * w2 * w3 - w1 * (w1 - w2 + w3)) *
                        (w1 * (w1 - w2 + w3) + 2 * w2 * w3 - w1 * (w1 - w2 + w3))) :=
      Int.mul_nonneg (by omega) (int_sq_nonneg _)
    have t2 : 0 ≤ w2 * ((w1 * (w1 - w2 + w3) + 2 * w2 * w3 + w1 * (w1 - w2 + w3)) *
                        (w1 * (w1 - w2 + w3) + 2 * w2 * w3 + w1 * (w1 - w2 + w3))) :=
      Int.mul_nonneg (by omega) (int_sq_nonneg _)
    have hb2 : 0 < (w1 * (w1 - w2 + w3) + 2 * w2 * w3) * (w1 * (w1 - w2 + w3) + 2 * w2 * w3) :=
      Int.mul_pos hb hb
    have t3 : 0 < 4 * w3 * ((w1 * (w1 - w2 + w3) + 2 * w2 * w3) * (w1 * (w1 - w2 + w3) + 2 * w2 * w3)) :=
      Int.mul_pos (by omega) hb2
    omega
  · have hid := ancilla_1q_explicit_witness_identity w1 w2 w3
    dsimp only at hid
    have hw2sq : 0 < w2 * w2 := Int.mul_pos hw2 hw2
    have hw3sq : 0 < w3 * w3 := Int.mul_pos hw3 hw3
    have hpos1 : 0 < (w2 * w2) * (w3 * w3) := Int.mul_pos hw2sq hw3sq
    have hpos2 : 0 < w1 * (w1 - w2 + w3) + 3 * w2 * w3 := by grind
    have hprod : 0 < 8 * ((w2 * w2) * (w3 * w3)) * (w1 * (w1 - w2 + w3) + 3 * w2 * w3) :=
      Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 8) hpos1) hpos2
    grind
