-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.completedLFunction_eq_mul_continuedLFunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:11:26.61601+00:00
-- url     : https://prove2.me/submissions/f7f0912e-95fd-4e6e-a131-d1e000e19790

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Theorems.hex_11.hex_fb.Thm_GroundTheory_Global_HeckeCharacter_continuedLFunction_of_not
import Theorems.hex_4e.hex_7b.Thm_GroundTheory_Global_HeckeCharacter_continuedLFunction_of_ne
import Theorems.hex_63.hex_1f.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_pos
import Theorems.hex_00.hex_55.Thm_GroundTheory_Global_HeckeCharacter_gammaFactor_neg_of_forall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {s : ℂ} (hΓ : χ.gammaFactor s ≠ 0) :
    χ.completedLFunction s =
      (χ.discrNormConductor : ℂ) ^ (s / 2) * χ.gammaFactor s * χ.continuedLFunction s := by
  have hL : χ.continuedLFunction s = χ.normalizedLFunction s := by
    by_cases h : ∃ τ : ℝ, ∀ x : IdeleGroup K,
        (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I)
    · obtain ⟨τ, hτ⟩ := h
      refine continuedLFunction_of_ne hτ fun h0 ↦ hΓ ?_
      rw [h0]
      exact gammaFactor_neg_of_forall hτ
    · rw [χ.continuedLFunction_of_not h]
  have hA : (χ.discrNormConductor : ℂ) ^ (s / 2) * (χ.discrNormConductor : ℂ) ^ (-(s / 2)) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 χ.discrNormConductor_pos.ne'), add_neg_cancel, cpow_zero]
  rw [hL, normalizedLFunction]
  rw [show (χ.discrNormConductor : ℂ) ^ (s / 2) * χ.gammaFactor s *
      ((χ.discrNormConductor : ℂ) ^ (-(s / 2)) * (χ.gammaFactor s)⁻¹ * χ.completedLFunction s) =
      ((χ.discrNormConductor : ℂ) ^ (s / 2) * (χ.discrNormConductor : ℂ) ^ (-(s / 2))) *
        (χ.gammaFactor s * (χ.gammaFactor s)⁻¹) * χ.completedLFunction s by ring,
    hA, mul_inv_cancel₀ hΓ, one_mul, one_mul]
end GroundTheory.Global.HeckeCharacter
