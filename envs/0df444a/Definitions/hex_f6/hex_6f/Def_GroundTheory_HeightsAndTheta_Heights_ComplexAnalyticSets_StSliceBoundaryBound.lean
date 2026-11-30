-- Prove2me | Definitions.hex_f6.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBoundaryBound
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBoundaryBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:48:57.429167+00:00
-- url     : https://prove2.me/theorems/f66f9e89-da73-5ab9-aabe-e678b4ecb1c0
-- title:
--   St Slice Boundary Bound
-- statement:
--   Definitions and structural lemmas for St Slice Boundary Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StSliceBoundaryBound.lean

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
def SliceBoundaryBound.Statement : Prop :=
  ∀ (n e : ℕ) (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ))
    (g : MvPolynomial (Fin (e + 2) × Fin n) ℂ) (ℓ : Fin n → ℂ) (A : Matrix (Fin (e + 1)) (Fin n) ℂ)
    (F G : (Fin n → ℂ) → ℝ),
    IsProjPrime W → IsChowForm W (e + 2) g → linForm ℓ ∉ W →
    IsFiniteProjection (W ⊔ Ideal.span {linForm ℓ - 1}) A →
    (∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → F (t • x) = F x) →
    (∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → G (t • x) = G x) →
    ContDiffOn ℝ ∞ F {x | x ≠ 0} → ContDiffOn ℝ ∞ G {x | x ≠ 0} →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : (Fin n → ℂ) → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        |chartInt (W ⊔ Ideal.span {linForm ℓ - 1}) A G
              (vecCons (fun x => χ x * F x) fun _ x => Real.log (h.dualNorm x)) -
            chartInt (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => χ x * G x)
              (vecCons F fun _ x => Real.log (h.dualNorm x))| ≤
          C * ((∫ y, chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
                (vecCons χ fun _ x => Real.log (h.dualNorm x)) y) +
            Real.sqrt (chartInt (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
                (vecCons (fun x => χ x ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) -
              chartInt (W ⊔ Ideal.span {linForm ℓ - 1}) A χ
                (vecCons χ fun _ x => Real.log (h.dualNorm x))))
end
end GroundTheory.Heights₂.Heights


