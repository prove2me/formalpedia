-- Prove2me | solution 1 for GlobalTheory.TraceCasimir.sum_mul_dualD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:57:58.211409+00:00
-- url     : https://prove2.me/submissions/fe2cf4b1-815b-46c6-867c-9a3e1d0ea08f

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_65.hex_e2.Thm_GlobalTheory_TraceCasimir_trL_comm
import Theorems.hex_01.hex_e2.Thm_GlobalTheory_TraceCasimir_trL_eq_sum
import Theorems.hex_e3.hex_db.Thm_GlobalTheory_TraceCasimir_det_mul_repr
import Theorems.hex_52.hex_82.Thm_GlobalTheory_TraceCasimir_eq_zero_of_trL_mul_basis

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
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ A)
variable (hnd : ∀ x : A, (∀ y : A, LinearMap.trace ℤ A (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0)
include hnd
namespace GlobalTheory.TraceCasimir
theorem _root_.solution : ∑ k, b k * dualD b k = ((gram b).det : A) := by
  rw [← sub_eq_zero]
  apply eq_zero_of_trL_mul_basis b hnd
  intro j
  rw [sub_mul, map_sub, Finset.sum_mul, map_sum]
  have h1 : ∀ k, trL (b k * dualD b k * b j) = (gram b).det * b.repr (b j * b k) k := by
    intro k
    rw [trL_comm, ← mul_assoc, ← det_mul_repr]
  rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.mul_sum, ← trL_eq_sum b, ← zsmul_eq_mul,
    map_zsmul, smul_eq_mul, sub_self]
end GlobalTheory.TraceCasimir
