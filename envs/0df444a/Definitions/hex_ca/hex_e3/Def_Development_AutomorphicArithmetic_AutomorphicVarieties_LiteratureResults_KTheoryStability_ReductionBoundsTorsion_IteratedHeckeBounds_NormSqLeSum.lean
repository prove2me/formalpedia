-- Prove2me | Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:16:42.920892+00:00
-- url     : https://prove2.me/theorems/cae329d5-456b-5ca7-a6e2-17d1818f4358
-- title:
--   Norm Sq Le Sum
-- statement:
--   Definitions and structural lemmas for Norm Sq Le Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/NormSqLeSum.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace PositivityTheory.KB.JoinReconstruction
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def sx (q : ℕ) : Set (Fin q → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1}
def pt {q : ℕ} (y : Fin (q + 1) → V) (t : Fin q → ℝ) : V := y 0 + ∑ j, t j • (y j.succ - y 0)
end PositivityTheory.KB.JoinReconstruction
end


