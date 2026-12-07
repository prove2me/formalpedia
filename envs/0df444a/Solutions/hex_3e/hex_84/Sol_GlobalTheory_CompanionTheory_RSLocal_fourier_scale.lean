-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLocal.fourier_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:55.461982+00:00
-- url     : https://prove2.me/submissions/fb214201-7e8a-46fd-94ac-7abbbded1760

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalSecond
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_c8.hex_5c.Thm_GroundTheory_LocalField_integral_comp_mul_left
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal NNReal Convolution
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLocal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSLocal
theorem _root_.solution (μ : Measure F) [μ.IsAddHaarMeasure] (ψ : AddChar F Circle) (b : Fˣ) (f : F → ℂ) (w : F) :
    ∫ y, f y * (ψ (y * w) : ℂ) ∂μ =
      ((modulus (b : F) : ℝ) : ℂ) * localFourier μ ψ (fun x => f (b * x)) (b * w) := by
  have h := integral_comp_mul_left μ b.ne_zero (fun y => f y * (ψ (y * w) : ℂ))
  have hm : ((modulus (b : F) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (modulus_ne_zero b.ne_zero)
  have e : localFourier μ ψ (fun x => f (b * x)) (b * w) = ∫ x, f (b * x) * (ψ (b * x * w) : ℂ) ∂μ := by
    unfold localFourier
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show _ * _ = _ * _
    rw [show x * (b * w) = b * x * w by ring]
  rw [e, h, Complex.real_smul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
end GlobalTheory.CompanionTheory.RSLocal
