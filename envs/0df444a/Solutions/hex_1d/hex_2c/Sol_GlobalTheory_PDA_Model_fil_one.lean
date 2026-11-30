-- Prove2me | solution 1 for GlobalTheory.PDA.Model.fil_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:19:19.042263+00:00
-- url     : https://prove2.me/submissions/42afe86d-d13f-45f1-b948-b483ed42427e

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers Polynomial TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA.Model
theorem _root_.solution (δ : DividedPowers J) : fil δ 1 = J := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun x hx ↦
    Ideal.subset_span ⟨[(1, x)], by simpa using hx, by simp, by simp [δ.dpow_one hx]⟩
  rintro _ ⟨l, hl, hs, rfl⟩
  induction l with
  | nil => simp at hs
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, SetLike.mem_coe]
    by_cases h : p.1 = 0
    · refine J.mul_mem_left _ (ih (fun q hq ↦ hl q (by simp [hq])) ?_)
      simpa [h] using hs
    · exact J.mul_mem_right _ (δ.dpow_mem h (hl p (by simp)))
end GlobalTheory.PDA.Model
