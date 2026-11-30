-- Prove2me | solution 1 for GlobalTheory.T.coeff_eq_zero_of_exp_decay_of_integral_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:20:48.092759+00:00
-- url     : https://prove2.me/submissions/ebdc724a-1628-4d20-81a2-d7ba336f7ced

import Mathlib
import Definitions.hex_b0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfExpDecayOfIntegralIdentity
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_d3.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfExpDecayOfIntegralIdentityStatement
import Theorems.hex_6e.hex_c8.Thm_GlobalTheory_ode_coeff_zero_of_decay_ends


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (v : ℝ → ℂ) (K c : ℂ) (C α β : ℝ) (w : ℕ), 1 ≤ w → 0 < α → 0 < β → K ≠ 0 → (∀ y : ℝ, 0 < y → ‖v y‖ ≤ C * y ^ ((w : ℝ) / 2) * Real.exp (-α * y)) → (∀ a b : ℝ, 0 < a → a ≤ b → v b - v a = K * c * ∫ y in a..b, (y : ℂ) ^ w * (Real.exp (-β * y) : ℂ)) → c = 0 := by
  first | exact @GlobalTheory.ode_coeff_zero_of_decay_ends | exact GlobalTheory.ode_coeff_zero_of_decay_ends | (intros; apply GlobalTheory.ode_coeff_zero_of_decay_ends <;> assumption)
end _root_.GlobalTheory.T
