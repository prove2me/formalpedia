-- Prove2me | solution 1 for MMSAuditStability.rbpEq_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:32:26.50081+00:00
-- url     : https://prove2.me/submissions/21c518a5-040f-4f08-a3a7-406fc2daf348

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_c4.hex_f7.Thm_MMSAuditStability_evalB_eq_of_bEq
import Theorems.hex_a3.hex_5e.Thm_MMSAuditStability_evalB_mul

open MMSAuditStability

theorem solution (x y : RatBPoly) (h : rbpEq x y = true) (u w : Int) :
    evalB u w x.num * evalB u w y.den = evalB u w y.num * evalB u w x.den := by
  have h1 := evalB_eq_of_bEq _ _ h u w
  rw [evalB_mul, evalB_mul] at h1
  exact h1
