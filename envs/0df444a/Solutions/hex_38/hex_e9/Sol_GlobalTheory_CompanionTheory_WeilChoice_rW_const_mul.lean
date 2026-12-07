-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilChoice.rW_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:22.10748+00:00
-- url     : https://prove2.me/submissions/1f7a491a-b494-427e-b046-798ff8c86144

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilChoice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace GlobalTheory.CompanionTheory.WeilChoice
theorem _root_.solution (χ : AddChar F Circle) (σ : E ≃ₐ[F] E) (μE : Measure E) (lam : ℂ) (a b c d : F)
    (k : ℂ) (Φ : E → ℂ) (z : E) :
    rW χ σ μE lam a b c d (fun y => k * Φ y) z = k * rW χ σ μE lam a b c d Φ z := by
  rw [rW, rW]
  split_ifs with hc
  · ring
  · have e : ∫ u, (χ ((a * Algebra.norm F z + d * Algebra.norm F u -
          Algebra.trace F E (σ z * u)) / c) : ℂ) * (k * Φ u) ∂μE =
        k * ∫ u, (χ ((a * Algebra.norm F z + d * Algebra.norm F u -
          Algebra.trace F E (σ z * u)) / c) : ℂ) * Φ u ∂μE := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      show (χ _ : ℂ) * (k * Φ u) = k * ((χ _ : ℂ) * Φ u)
      ring
    rw [e]
    ring
end GlobalTheory.CompanionTheory.WeilChoice
