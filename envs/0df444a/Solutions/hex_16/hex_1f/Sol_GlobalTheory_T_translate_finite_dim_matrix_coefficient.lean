-- Prove2me | solution 1 for GlobalTheory.T.translate_finite_dim_matrix_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:02.921478+00:00
-- url     : https://prove2.me/submissions/fdb0deae-096b-4a54-9078-992befdbba39

import Mathlib
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateFiniteDimMatrixCoefficient
import Mathlib
import Definitions.hex_a7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateFiniteDimMatrixCoefficientStatement
import Theorems.hex_20.hex_95.Thm_GlobalTheory_exists_matrix_rep_of_finiteDimensional_translates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] (H : Set G) (Fn : G → ℂ), (∀ s : G, Continuous fun t : G => t * s) → Continuous Fn → (∀ γ ∈ H, ∀ t, Fn (γ * t) = Fn t) → FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun s : G => fun t => Fn (t * s))) → ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (a : Fin d → Fin d → ℂ), (∀ γ ∈ H, ρ γ = 1) ∧ (∀ i j, Continuous fun s => ρ s i j) ∧ ∀ t, Fn t = ∑ i, ∑ j, a i j * ρ t i j := by
  first | exact @GlobalTheory.exists_matrix_rep_of_finiteDimensional_translates | exact GlobalTheory.exists_matrix_rep_of_finiteDimensional_translates | (intros; apply GlobalTheory.exists_matrix_rep_of_finiteDimensional_translates <;> assumption)
end _root_.GlobalTheory.T
