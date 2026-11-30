-- Prove2me | solution 1 for GlobalTheory.TraceCasimir.trL_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:30:35.016353+00:00
-- url     : https://prove2.me/submissions/9d117396-d852-4d72-a65f-1b0f8abac14c

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_e1.hex_10.Thm_GlobalTheory_TraceCasimir_trL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceCasimir
variable {A : Type} [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A]
namespace GlobalTheory.TraceCasimir
theorem _root_.solution {n : ℕ} (b : Module.Basis (Fin n) ℤ A) (z : A) :
    trL z = ∑ k, b.repr (z * b k) k := by
  rw [trL_apply, LinearMap.trace_eq_matrix_trace ℤ b, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
end GlobalTheory.TraceCasimir
