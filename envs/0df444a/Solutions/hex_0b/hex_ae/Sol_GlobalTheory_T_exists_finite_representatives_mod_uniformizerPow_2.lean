-- Prove2me | solution 2 for GlobalTheory.T.exists_finite_representatives_mod_uniformizerPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:45.866859+00:00
-- url     : https://prove2.me/submissions/e049cbf8-4d2d-4cc7-b566-56d59579986d

import Mathlib
import Definitions.hex_eb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteRepresentativesModUniformizerPow
import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_6e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteRepresentativesModUniformizerPowStatement
import Theorems.hex_9b.hex_67.Thm_GlobalTheory_UnramReps_exists_reps_mod_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q : ℕ),
  Formalism.UG.IsUnramInv ϖ σ q → ∀ K : ℕ, ∃ R : Finset L, (∀ r ∈ R, r ∈ Formalism.UG.intL L) ∧
    ∀ c ∈ Formalism.UG.intL L, ∃ r ∈ R, Valued.v (c - r) ≤ Valued.v ϖ ^ K := by
  first | exact @GlobalTheory.UnramReps.exists_reps_mod_pow | exact GlobalTheory.UnramReps.exists_reps_mod_pow | (intros; apply GlobalTheory.UnramReps.exists_reps_mod_pow <;> assumption)
end _root_.GlobalTheory.T
