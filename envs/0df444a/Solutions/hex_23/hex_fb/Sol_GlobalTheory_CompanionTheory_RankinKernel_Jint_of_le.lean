-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.Jint_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:24.030983+00:00
-- url     : https://prove2.me/submissions/3fdaaf9f-fb98-4c38-9463-a5ed24429790

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_41.hex_a7.Thm_GlobalTheory_CompanionTheory_RankinKernel_setLIntegral_ePow_shift
import Theorems.hex_bf.hex_40.Thm_GroundTheory_LocalField_measurableSet_valBall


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
theorem _root_.solution (μ : Measure F) [μ.IsAddHaarMeasure] (a : ℝ) (n : ℤ) {u₁ u₃ : F} (h₁ : u₁ ≠ 0)
    (hle : modulus u₃ ≤ modulus u₁) :
    Jint μ a n u₁ u₃ = ePow a u₁ * (∫⁻ y in (valBall F n : Set F), ePow a y ∂μ) * μ (valBall F n) := by
  unfold Jint
  rw [setLIntegral_congr_fun (measurableSet_valBall n)
    (fun y hy => setLIntegral_ePow_shift μ a n h₁ hle hy), setLIntegral_const]
end GlobalTheory.CompanionTheory.RankinKernel
