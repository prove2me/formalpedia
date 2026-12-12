-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_fallFact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:19:12.52648+00:00
-- url     : https://prove2.me/submissions/f14ff372-1df7-47cb-bd94-922d73e83413

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_d1.hex_fb.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_mul

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (c0 c1 x : Int) :
    ∀ r : Nat, evalPoly (polyFallFact c0 c1 r) x = fallFactInt (c0 + c1 * x) r
  | 0 => by simp [polyFallFact, evalPoly, fallFactInt]
  | k + 1 => by
    simp only [polyFallFact, evalPoly_mul, solution c0 c1 x k, evalPoly, fallFactInt]
    have h : c0 - (k : Int) + x * (c1 + x * 0) = c0 + c1 * x - (k : Int) := by
      rw [Int.mul_zero, Int.add_zero, Int.mul_comm x c1]; omega
    rw [h]
