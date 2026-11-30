-- Prove2me | solution 1 for GlobalTheory.exists_separability_element_of_trace_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:07:55.554992+00:00
-- url     : https://prove2.me/submissions/18a7e2c9-6f7e-4dc4-801e-4fa32a1f6e0d

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_af.hex_30.Thm_GlobalTheory_TraceCasimir_det_ne_zero
import Theorems.hex_08.hex_a7.Thm_GlobalTheory_TraceCasimir_sum_mul_dualD
import Theorems.hex_bc.hex_e2.Thm_GlobalTheory_TraceCasimir_balanced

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
open GlobalTheory.TraceCasimir
namespace GlobalTheory
theorem _root_.solution :
    ∀ (A : Type) [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A],
      (∀ x : A, (∀ y : A, LinearMap.trace ℤ A (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0) →
      ∃ (N : ℤ) (k : ℕ) (x y : Fin k → A), N ≠ 0 ∧ ∑ j, x j * y j = (N : A) ∧
        ∀ c : A, ∑ j, (c * x j) ⊗ₜ[ℤ] y j = ∑ j, x j ⊗ₜ[ℤ] (y j * c) := by
  intro A _ _ _ hnd
  let b := Module.finBasis ℤ A
  exact ⟨(gram b).det, _, b, dualD b, det_ne_zero b hnd, sum_mul_dualD b hnd, balanced b hnd⟩
end GlobalTheory
