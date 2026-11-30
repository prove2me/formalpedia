-- Prove2me | solution 1 for GlobalTheory.T.left_mul_unitary_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:18:03.617111+00:00
-- url     : https://prove2.me/submissions/97d7ea41-d571-43d2-8c7f-e17ca3f45e17

import Mathlib
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulUnitaryRepresentation
import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_b9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulUnitaryRepresentationStatement
import Theorems.hex_a9.hex_c0.Thm_GlobalTheory_LeftMulRep_leftMul_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] (K : Set G) (m : ℕ) (A : G → Matrix (Fin m) (Fin m) ℂ), A 1 = 1 → (∀ k ∈ K, ∀ k' ∈ K, A (k * k') = A k * A k') → (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ) → ContinuousOn A K → leftMul A 1 = 1 ∧ (∀ k ∈ K, ∀ k' ∈ K, leftMul A (k * k') = leftMul A k * leftMul A k') ∧ (∀ k ∈ K, ∀ v, ‖leftMul A k v‖ = ‖v‖) ∧ ∀ v, ContinuousOn (fun k => leftMul A k v) K := by
  first | exact @GlobalTheory.LeftMulRep.leftMul_spec | exact GlobalTheory.LeftMulRep.leftMul_spec | (intros; apply GlobalTheory.LeftMulRep.leftMul_spec <;> assumption)
end _root_.GlobalTheory.T
