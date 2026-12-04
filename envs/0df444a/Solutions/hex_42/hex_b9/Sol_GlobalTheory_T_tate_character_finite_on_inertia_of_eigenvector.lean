-- Prove2me | solution 1 for GlobalTheory.T.tate_character_finite_on_inertia_of_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:54:30.490155+00:00
-- url     : https://prove2.me/submissions/e6fbc154-743d-4ff7-b52e-a932997f430f

import Mathlib
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateCharacterFiniteOnInertiaOfEigenvector
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateCharacterFiniteOnInertiaOfEigenvectorStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_19.hex_6b.Thm_GlobalTheory_TateEigen_finite_on_inertia


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (η : GQ l →* ℤ_[l]ˣ) (y : ℂ_[l]), y ≠ 0 → (∀ g : GQ l, Per.σC g y = algebraMap ℚ_[l] ℂ_[l] ((η g : ℤ_[l]) : ℚ_[l]) * y) → ∃ N : ℕ, 0 < N ∧ ∀ γ ∈ (MaximalUnramifiedExtension l).fixingSubgroup, η γ ^ N = 1 := by
  first | exact @GlobalTheory.TateEigen.finite_on_inertia | exact GlobalTheory.TateEigen.finite_on_inertia | (intros; apply GlobalTheory.TateEigen.finite_on_inertia <;> assumption)
end _root_.GlobalTheory.T
