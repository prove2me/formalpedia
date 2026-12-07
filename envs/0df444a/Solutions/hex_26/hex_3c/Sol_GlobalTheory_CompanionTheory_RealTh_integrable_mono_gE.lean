-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealTh.integrable_mono_gE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:16:25.643576+00:00
-- url     : https://prove2.me/submissions/d199ea35-00ae-450d-9e85-79a917853e18

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_70.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideMore
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Theorems.hex_14.hex_2b.Thm_GlobalTheory_CompanionTheory_RealTh_continuous_gE
import Theorems.hex_76.hex_d7.Thm_GlobalTheory_CompanionTheory_RealTh_norm_gE
import Theorems.hex_02.hex_b9.Thm_GlobalTheory_CompanionTheory_RealTh_integrable_norm_pow_gauss

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTh
namespace GlobalTheory.CompanionTheory.RealTh
theorem _root_.solution (A : ℂ) (hA : 0 < A.re) (β : ℝ) (k l : ℕ) :
    Integrable (fun u : ℂ => conj u ^ k * u ^ l * gE A (Complex.I * β) u) := by
  refine (integrable_norm_pow_gauss hA (k + l)).mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · have := continuous_gE A (Complex.I * β)
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, norm_gE, pow_add]
end GlobalTheory.CompanionTheory.RealTh
