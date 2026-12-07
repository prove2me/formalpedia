-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_ne__d7951193786d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:06.143119+00:00
-- url     : https://prove2.me/submissions/2702608b-93b3-466b-8024-b06354ee88dd

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
import Theorems.hex_2e.hex_6d.Thm_GlobalTheory_CompanionTheory_RealWeil_rWR_ne
import Theorems.hex_8b.hex_83.Thm_GlobalTheory_CompanionTheory_RealWeil_sgR_mul_abs_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Ad3.K Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealWeil
open Filter Topology
open scoped FourierTransform
namespace GlobalTheory.CompanionTheory.RealWeil
theorem _root_.solution (a b d : ℝ) {c : ℝ} (hc : c ≠ 0) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR a b c d Φ z = Complex.I * ((-c⁻¹ : ℝ) : ℂ) *
      ∫ u, ee ((a * Complex.normSq z + d * Complex.normSq u - 2 * (conj z * u).re) / c) * Φ u ∂volC := by
  have h := sgR_mul_abs_inv (neg_ne_zero.2 hc)
  rw [abs_neg, inv_neg] at h
  rw [rWR_ne a b d hc, mul_assoc Complex.I, h]
end GlobalTheory.CompanionTheory.RealWeil
