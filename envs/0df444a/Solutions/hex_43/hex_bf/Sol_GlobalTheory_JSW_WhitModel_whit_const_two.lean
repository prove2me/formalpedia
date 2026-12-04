-- Prove2me | solution 1 for GlobalTheory.JSW.WhitModel.whit_const_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:30:58.367725+00:00
-- url     : https://prove2.me/submissions/af79f501-3194-4c4f-93e7-8da6af01f211

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Theorems.hex_c1.hex_c7.Thm_GlobalTheory_JSW_WhitModel_whit_mul
import Theorems.hex_02.hex_13.Thm_GlobalTheory_JSW_WhitModel_exists_psiN_ne_one
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.WhitModel
open GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.JSW.WhitModel
theorem _root_.solution : whit (fun _ : GA E 2 => (1 : ℂ)) 1 = 0 := by
  obtain ⟨u, hu, h⟩ := exists_psiN_ne_one (E := E)
  have h1 := whit_mul (F := fun _ : GA E 2 => (1 : ℂ)) continuous_const (fun _ _ => rfl) hu 1
  have h2 : whit (fun _ : GA E 2 => (1 : ℂ)) (u * 1) = whit (fun _ : GA E 2 => (1 : ℂ)) 1 := rfl
  rw [h2] at h1
  by_contra h0
  exact h ((mul_eq_right₀ h0).1 h1.symm)
end GlobalTheory.JSW.WhitModel
