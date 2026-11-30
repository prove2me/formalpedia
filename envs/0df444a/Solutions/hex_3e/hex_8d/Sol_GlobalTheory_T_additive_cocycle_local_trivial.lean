-- Prove2me | solution 1 for GlobalTheory.T.additive_cocycle_local_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:11:06.507019+00:00
-- url     : https://prove2.me/submissions/dfc25f4c-48b3-4d9b-9657-0cc0265761f0

import Mathlib
import Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleLocalTrivial
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleLocalTrivialStatement
import Theorems.hex_98.hex_55.Thm_GlobalTheory_RealPeriodCocycle_main
import Theorems.hex_a6.hex_36.Thm_GlobalTheory_RealTranslCob_main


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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ H : Fl g → Pt E g → ℂ, (∀ l ∈ stdLat g, DifferentiableOn ℂ (H l) (cov U g)) → (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, H (l + l') P = H l (transl τ l' P) + H l' P) → ∀ b ∈ U, ∃ V : Set E, IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧ ∃ K : Pt E g → ℂ, DifferentiableOn ℂ K (cov V g) ∧ ∀ i : Fin g, ∀ P ∈ cov V g, H (Pi.single (Sum.inr i) (1 : ℝ)) P = K (transl τ (Pi.single (Sum.inr i) (1 : ℝ)) P) - K P := by
  first | exact @GlobalTheory.RealTranslCob.main | exact GlobalTheory.RealTranslCob.main | (intros; apply GlobalTheory.RealTranslCob.main <;> assumption)
end _root_.GlobalTheory.T
