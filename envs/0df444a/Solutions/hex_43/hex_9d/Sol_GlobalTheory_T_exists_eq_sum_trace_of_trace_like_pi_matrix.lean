-- Prove2me | solution 1 for GlobalTheory.T.exists_eq_sum_trace_of_trace_like_pi_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:39:14.862161+00:00
-- url     : https://prove2.me/submissions/97c0bc58-db35-4bf0-9ec4-7a4455cbba1f

import Mathlib
import Definitions.hex_e6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralLinearFormPiMatrixEqSumTrace
import Mathlib
import Definitions.hex_81.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralLinearFormPiMatrixEqSumTraceStatement
import Theorems.hex_19.hex_78.Thm_GlobalTheory_centralLinearForm_pi_matrix_eq_sum_trace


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
theorem _root_.solution : ∀ (k : Type) [Field k] (N : ℕ) (n : Fin N → ℕ) (τ : (Π i, Matrix (Fin (n i)) (Fin (n i)) k) →ₗ[k] k), (∀ x y, τ (x * y) = τ (y * x)) → ∃ c : Fin N → k, ∀ x, τ x = ∑ i, c i * (x i).trace := by
  first | exact @GlobalTheory.centralLinearForm_pi_matrix_eq_sum_trace | exact GlobalTheory.centralLinearForm_pi_matrix_eq_sum_trace | (intros; apply GlobalTheory.centralLinearForm_pi_matrix_eq_sum_trace <;> assumption)
end _root_.GlobalTheory.T
