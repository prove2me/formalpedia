-- Prove2me | solution 1 for Airr_86VV0F.OV97.obstruction_val_neg
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:33:55.889976+00:00
-- url     : https://prove2.me/submissions/311b8ebb-5a3f-4f64-8e94-56c6018cee51

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (m mult : Nat) (hm : 0 < m) (hmult : 0 < mult) :
    -((4 * m : Int) * (fact (4 * m) : Int) * (mult : Int)) < 0 := by
  have pos : ∀ k : Nat, 0 < fact k := by
    intro k
    induction k with
    | zero => exact Nat.succ_pos 0
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
  have hf := pos (4 * m)
  apply Int.neg_neg_of_pos
  exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
