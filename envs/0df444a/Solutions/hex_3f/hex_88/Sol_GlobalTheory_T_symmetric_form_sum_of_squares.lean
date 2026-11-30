-- Prove2me | solution 1 for GlobalTheory.T.symmetric_form_sum_of_squares
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:53.941675+00:00
-- url     : https://prove2.me/submissions/1a3097e2-44a4-463e-a86a-15e9da8dfc6a

import Mathlib
import Definitions.hex_1a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFormSumOfSquares
import Mathlib
import Definitions.hex_bf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFormSumOfSquaresStatement
import Theorems.hex_d5.hex_84.Thm_GlobalTheory_two_mul_functional_eq_sum_diag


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
theorem _root_.solution : ∀ (X : Type) [AddCommGroup X] [Module.Finite ℤ X] (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), ∃ (m : ℕ) (y : Fin m → X) (a : Fin m → ℤ), ∀ β : LinearMap.BilinForm ℤ X, (∀ u v, β u v = β v u) → 2 * ℓ β = ∑ i, a i * β (y i) (y i) := by
  first | exact @GlobalTheory.two_mul_functional_eq_sum_diag | exact GlobalTheory.two_mul_functional_eq_sum_diag | (intros; apply GlobalTheory.two_mul_functional_eq_sum_diag <;> assumption)
end _root_.GlobalTheory.T
