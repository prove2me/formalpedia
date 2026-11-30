-- Prove2me | solution 1 for GlobalTheory.UnipotentFibration.pairSwap_involutive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:40.434516+00:00
-- url     : https://prove2.me/submissions/26bb0414-7b94-4da0-83d1-38f7daa4c2da

import Mathlib
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}
namespace GlobalTheory.UnipotentFibration
theorem _root_.solution : Function.Involutive (pairSwap (hnorm := hnorm)) := fun _ => rfl
end GlobalTheory.UnipotentFibration
