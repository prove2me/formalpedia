-- Prove2me | solution 1 for GlobalTheory.T.norm_form_integral_fourier_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:41:27.429486+00:00
-- url     : https://prove2.me/submissions/5677a7a7-0cf1-4edc-8047-992bb95f9241

import Mathlib
import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_38.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormIntegralFourierFactorization
import Definitions.hex_c3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormIntegralFourierFactorizationStatement
import Theorems.hex_da.hex_3e.Thm_GlobalTheory_CompanionTheory_WeilSquare_core_of_haar
import Theorems.hex_8a.hex_c3.Thm_GlobalTheory_CompanionTheory_WeilSquare_gauss_core
import Theorems.hex_b2.hex_fd.Thm_GlobalTheory_CompanionTheory_WeilSquare_setIntegral_ball_add
import Theorems.hex_56.hex_57.Thm_GlobalTheory_CompanionTheory_WeilSquare_square_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
namespace _root_.GlobalTheory.T
theorem _root_.solution : ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η => ∀ (a : Fˣ), ∀ Φ ∈ SBE E, ∃ n₀ : ℤ, ∀ n ≤ n₀,
  ∫ u, (χ ((a : F) * Algebra.norm F u) : ℂ) * FTE E χ σ Φ u ∂muE E χ =
    (∫ u in (valBall E n : Set E), (χ ((a : F) * Algebra.norm F u) : ℂ) ∂muE E χ) *
      ∫ z, (χ (-(Algebra.norm F z) / a) : ℂ) * Φ z ∂muE E χ := by
  first | exact @GlobalTheory.CompanionTheory.WeilSquare.gauss_core | exact GlobalTheory.CompanionTheory.WeilSquare.gauss_core | (intros; apply GlobalTheory.CompanionTheory.WeilSquare.gauss_core <;> assumption) | exact @GlobalTheory.CompanionTheory.WeilSquare.gauss_core | exact GlobalTheory.CompanionTheory.WeilSquare.gauss_core | (intros; apply GlobalTheory.CompanionTheory.WeilSquare.gauss_core <;> assumption) | exact @GlobalTheory.CompanionTheory.WeilSquare.core_of_haar | exact GlobalTheory.CompanionTheory.WeilSquare.core_of_haar | (intros; apply GlobalTheory.CompanionTheory.WeilSquare.core_of_haar <;> assumption) | exact @GlobalTheory.CompanionTheory.WeilSquare.setIntegral_ball_add | exact GlobalTheory.CompanionTheory.WeilSquare.setIntegral_ball_add | (intros; apply GlobalTheory.CompanionTheory.WeilSquare.setIntegral_ball_add <;> assumption) | exact @GlobalTheory.CompanionTheory.WeilSquare.square_identity | exact GlobalTheory.CompanionTheory.WeilSquare.square_identity | (intros; apply GlobalTheory.CompanionTheory.WeilSquare.square_identity <;> assumption)
end _root_.GlobalTheory.T
