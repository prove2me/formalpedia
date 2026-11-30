-- Prove2me | Definitions.hex_29.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightDerivativeSmoothOnIndefiniteUnitaryGroup
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightDerivativeSmoothOnIndefiniteUnitaryGroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:56:57.446629+00:00
-- url     : https://prove2.me/theorems/29ea0582-65ef-4fea-94f0-32915866b0c3
-- title:
--   Right Derivative Smooth On Indefinite Unitary Group
-- statement:
--   Definitions and structural lemmas for Right Derivative Smooth On Indefinite Unitary Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightDerivativeSmoothOnIndefiniteUnitaryGroup.lean

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ContDiff
open scoped Nat Topology
noncomputable section
namespace GlobalTheory.RightDerivSmooth
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end GlobalTheory.RightDerivSmooth
section
open GlobalTheory.RightDerivSmooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
example : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl


