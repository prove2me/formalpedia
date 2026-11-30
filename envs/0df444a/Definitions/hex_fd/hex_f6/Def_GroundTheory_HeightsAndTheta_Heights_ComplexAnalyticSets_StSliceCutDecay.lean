-- Prove2me | Definitions.hex_fd.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutDecay
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutDecay
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:49:15.620052+00:00
-- url     : https://prove2.me/theorems/fdf665ee-4947-5683-a3c6-deb91f332073
-- title:
--   St Slice Cut Decay
-- statement:
--   Definitions and structural lemmas for St Slice Cut Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StSliceCutDecay.lean

import Mathlib
import Definitions.hex_16.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
def SliceCutDecay.Statement : Prop :=
  ∀ (n e : ℕ) (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ))
    (g : MvPolynomial (Fin (e + 2) × Fin n) ℂ) (ℓ : Fin n → ℂ) (A : Matrix (Fin (e + 1)) (Fin n) ℂ),
    IsProjPrime W → IsChowForm W (e + 2) g → linForm ℓ ∉ W →
    IsFiniteProjection (W ⊔ Ideal.span {linForm ℓ - 1}) A →
      ∃ C : ℝ, ∀ k : ℕ,
        (∫ y, chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
            (vecCons (sliceCut h k) fun _ x => Real.log (h.dualNorm x)) y) ≤ C / ((k : ℝ) + 1) ∧
          chartInt (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
              (vecCons (fun x => sliceCut h k x ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) -
            chartInt (W ⊔ Ideal.span {linForm ℓ - 1}) A (sliceCut h k)
              (vecCons (sliceCut h k) fun _ x => Real.log (h.dualNorm x)) ≤ C / ((k : ℝ) + 1)
end
end GroundTheory.Heights₂.Heights


