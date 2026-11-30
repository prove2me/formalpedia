-- Prove2me | solution 1 for GlobalTheory.T.additive_cocycle_normalized_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:05:36.959796+00:00
-- url     : https://prove2.me/submissions/d870dd77-9135-4ac9-8b18-ab32598bbfe0

import Mathlib
import Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleNormalizedTrivial
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ab.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleNormalizedTrivialStatement
import Theorems.hex_57.hex_0e.Thm_GlobalTheory_PeriodCocycle_exists_coboundary_add_char


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ H : Fl g → Pt E g → ℂ, (∀ l ∈ stdLat g, DifferentiableOn ℂ (H l) (cov U g)) → (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, H (l + l') P = H l (transl τ l' P) + H l' P) → (∀ i : Fin g, ∀ P ∈ cov U g, H (Pi.single (Sum.inr i) (1 : ℝ)) P = 0) → ∀ b ∈ U, ∃ V : Set E, IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧ ∃ K : Pt E g → ℂ, DifferentiableOn ℂ K (cov V g) ∧ ∃ μ : Fl g → E → ℂ, (∀ l ∈ stdLat g, DifferentiableOn ℂ (μ l) V) ∧ (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ b' ∈ V, μ (l + l') b' = μ l b' + μ l' b') ∧ ∀ l ∈ stdLat g, ∀ P ∈ cov V g, H l P = K (transl τ l P) - K P + μ l P.1 := by
  first | exact @GlobalTheory.PeriodCocycle.exists_coboundary_add_char | exact GlobalTheory.PeriodCocycle.exists_coboundary_add_char | (intros; apply GlobalTheory.PeriodCocycle.exists_coboundary_add_char <;> assumption)
end _root_.GlobalTheory.T
