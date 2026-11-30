-- Prove2me | solution 1 for GlobalTheory.T.hermitian_bounded_form_mulVec_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:27:26.769128+00:00
-- url     : https://prove2.me/submissions/187b7fe6-8fb1-484f-ac91-ec90e5dd8727

import Mathlib
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_e8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBoundStatement
import Theorems.hex_c1.hex_a2.Thm_GlobalTheory_hermitian_mulVec_norm_le_of_quadForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ), M.IsHermitian → (∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re ∧ (star v ⬝ᵥ M *ᵥ v).re ≤ c * ‖v‖ ^ 2) → ∀ x : Fin n → ℂ, ‖M *ᵥ x‖ ≤ 4 * n * c * ‖x‖ := by
  first | exact @GlobalTheory.hermitian_mulVec_norm_le_of_quadForm | exact GlobalTheory.hermitian_mulVec_norm_le_of_quadForm | (intros; apply GlobalTheory.hermitian_mulVec_norm_le_of_quadForm <;> assumption)
end _root_.GlobalTheory.T
