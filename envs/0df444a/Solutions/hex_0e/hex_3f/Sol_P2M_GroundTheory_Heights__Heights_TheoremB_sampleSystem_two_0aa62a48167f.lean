-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_0aa62a48167f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:23.054295+00:00
-- url     : https://prove2.me/submissions/54f085a1-b824-469f-8590-44605de02a38

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Theorems.hex_a9.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_sampleForm_mem_daebc54e9b48
import Theorems.hex_a4.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_sqPoly_ne_zero_aae5510543d8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
attribute [instance] VolumeSystem.compFintype VolumeSystem.clGroup VolumeSystem.clModule
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (B : ℤ) :
    let VS := sampleSystem 2 (by norm_num)
    VS.P B = C 2 * (antisymDelta (Fin d1.f) d1.N * sampleForm) ∧
      VS.hFl = antisymDelta (Fin d1.f) d1.N * sampleForm ∧
      sampleForm ∈ invForms d1 ∧ sampleForm ≠ 0 ∧ VS.P B ≠ 0 ∧ VS.RB B ≠ 0 := by
  intro VS
  have hform : sampleForm ≠ 0 := by
    intro h
    have := congrArg (eval (fun p => if p = p0 then (1 : ℝ) else 0)) h
    simp [sampleForm, lowerSum_rankTwo, upperSum_rankTwo] at this
  have hRB : VS.RB B = sqPoly := by
    show C 2 * sqPoly - (1 : ℝ) • sqPoly = sqPoly
    rw [one_smul, C_mul', two_smul, add_sub_cancel_right]
  refine ⟨rfl, rfl, sampleForm_mem, hform, ?_, ?_⟩
  · show C 2 * sqPoly ≠ 0
    exact mul_ne_zero (by simp) sqPoly_ne_zero
  · rw [hRB]; exact sqPoly_ne_zero
end GroundTheory.Heights₂.Heights.TheoremB
