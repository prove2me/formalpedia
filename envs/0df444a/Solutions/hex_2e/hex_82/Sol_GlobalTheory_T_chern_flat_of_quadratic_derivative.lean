-- Prove2me | solution 1 for GlobalTheory.T.chern_flat_of_quadratic_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:40.06073+00:00
-- url     : https://prove2.me/submissions/c3b86c1a-e066-4f2e-8c87-3ae14595f1af

import Mathlib
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFlatOfQuadraticDerivative
import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_5f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFlatOfQuadraticDerivativeStatement
import Theorems.hex_b6.hex_cd.Thm_GlobalTheory_ThetaMetDdc_chernIsFlat_exp_quad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ContDiffOn ℝ ∞ (flat τ) (cov B g) → ContDiffOn ℝ ∞ (quad τ) (cov B g) → ContDiffOn ℝ ∞ (reQuad τ) (cov B g) → (∀ P ∈ cov B g, ∀ v : Pt E g, fderiv ℝ (quad τ) P (Complex.I • v) = fderiv ℝ (reQuad τ) P v + 2 * ∑ i, flat τ P (Sum.inl i) * dflat τ P v (Sum.inr i)) → ChernIsFlat B τ (fun P => Real.exp (-2 * π * quad τ P)) := by
  first | exact @GlobalTheory.ThetaMetDdc.chernIsFlat_exp_quad | exact GlobalTheory.ThetaMetDdc.chernIsFlat_exp_quad | (intros; apply GlobalTheory.ThetaMetDdc.chernIsFlat_exp_quad <;> assumption)
end _root_.GlobalTheory.T
