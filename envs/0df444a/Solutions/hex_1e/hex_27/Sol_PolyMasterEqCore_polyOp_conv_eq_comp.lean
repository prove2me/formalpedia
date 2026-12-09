-- Prove2me | solution 1 for PolyMasterEqCore.polyOp_conv_eq_comp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:02:46.009833+00:00
-- url     : https://prove2.me/submissions/3d1be8c5-878b-4ede-8d53-aee0e75e1554

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA
import Theorems.hex_eb.hex_ad.Thm_PolyMasterEqCore_applyPoly_add
import Theorems.hex_0a.hex_78.Thm_PolyMasterEqCore_applyPoly_scale

open PolyMasterEqCore

theorem solution (p q : List Int) (E : Nat → Int) (t : Nat) :
    applyPoly (polyMul p q) E t = applyPoly p (applyPoly q E) t := by
  induction p generalizing t with
  | nil => rfl
  | cons c ps ih =>
    unfold polyMul
    rw [applyPoly_add, applyPoly_scale]
    change c * applyPoly q E t + (0 * E t + applyPoly (polyMul ps q) E (t + 1)) =
      c * applyPoly q E t + applyPoly ps (applyPoly q E) (t + 1)
    rw [Int.zero_mul, Int.zero_add, ih (t + 1)]
