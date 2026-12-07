-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.Jint_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:36.735651+00:00
-- url     : https://prove2.me/submissions/180fda64-c8f3-458a-9fab-83fa91209df5

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_33.hex_0c.Thm_GlobalTheory_CompanionTheory_RankinKernel_ePow_neg
import Theorems.hex_8a.hex_7b.Thm_GlobalTheory_CompanionTheory_RankinKernel_measurable_ePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinKernel
theorem _root_.solution (μ : Measure F) [μ.IsAddHaarMeasure] (a : ℝ) (n : ℤ) (u₁ u₃ : F) :
    Jint μ a n u₁ u₃ = Jint μ a n u₃ u₁ := by
  unfold Jint
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun y₃ => lintegral_congr fun y₁ => ?_
    rw [← ePow_neg]
    congr 1
    ring
  · refine Measurable.aemeasurable ?_
    exact (measurable_ePow a).comp (by fun_prop)
end GlobalTheory.CompanionTheory.RankinKernel
