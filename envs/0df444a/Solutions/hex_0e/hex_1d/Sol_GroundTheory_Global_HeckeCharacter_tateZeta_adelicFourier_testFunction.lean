-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.tateZeta_adelicFourier_testFunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:17:47.722681+00:00
-- url     : https://prove2.me/submissions/62d5d8ce-bc75-4ffe-a31c-78e5a7cc9e0c

import Mathlib
import Definitions.hex_e1.hex_a3.Def_GroundTheory_GlobalFields_TateThesis_TateMainUnique
import Definitions.hex_27.hex_78.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourier
import Definitions.hex_a1.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremScaling
import Theorems.hex_63.hex_1f.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_pos
import Theorems.hex_5b.hex_a0.Thm_GroundTheory_Global_HeckeCharacter_globalZeta_adelicFourier_testFunction
import Theorems.hex_08.hex_fb.Thm_GroundTheory_Global_HeckeCharacter_exists_inv_ne_one
import Theorems.hex_bd.hex_fe.Thm_GroundTheory_Global_HeckeCharacter_differentiable_const_cpow_mul
import Theorems.hex_f1.hex_5c.Thm_GroundTheory_Global_HeckeCharacter_testFunction_mem
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot
import Theorems.hex_4e.hex_e0.Thm_GroundTheory_Global_adelicFourier_mem_schwartzBruhat
import Theorems.hex_b0.hex_d0.Thm_GroundTheory_Global_differentiable_tateZeta
import Theorems.hex_7e.hex_04.Thm_GroundTheory_Global_eq_tateZeta_of_differentiable
import Theorems.hex_c3.hex_f6.Thm_GroundTheory_Global_tateZeta_eq_globalZeta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {δ : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hδ : toFractionalIdeal (ofFinite δ) = idealUnit χ.conductor χ.conductor_ne_bot * differentUnit)
    (hχ : ∃ v : normOneSubgroup K, χ.toIdele (v : IdeleGroup K) ≠ 1) (s : ℂ) :
    tateZeta (adelicFourier K χ.testFunction) χ⁻¹ s =
      χ.fourierConst δ * (χ.toIdele (ofFinite δ) : ℂ) * (χ.discrNormConductor : ℂ) ^ s *
        tateZeta (χ⁻¹).testFunction χ⁻¹ s := by
  have hχ' := χ.exists_inv_ne_one hχ
  have h := eq_tateZeta_of_differentiable (adelicFourier_mem_schwartzBruhat χ.testFunction_mem) hχ'
    (G := fun s ↦ χ.fourierConst δ * (χ.toIdele (ofFinite δ) : ℂ) * (χ.discrNormConductor : ℂ) ^ s *
      tateZeta (χ⁻¹).testFunction χ⁻¹ s)
    (differentiable_const_cpow_mul (differentiable_tateZeta (χ⁻¹).testFunction_mem hχ') _
      χ.discrNormConductor_pos)
    fun s hs ↦ by
      rw [tateZeta_eq_globalZeta (χ⁻¹).testFunction_mem _ hs,
        χ.globalZeta_adelicFourier_testFunction hδ]
  exact (congrFun h s).symm
end GroundTheory.Global.HeckeCharacter
