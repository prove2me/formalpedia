-- Prove2me | Definitions.hex_5a.hex_0f.Def_DerivativeChainContinuation_Sixth12OneValidated
-- name    : DerivativeChainContinuation_Sixth12OneValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:50:31.804939+00:00
-- url     : https://prove2.me/theorems/5a0feb74-f51b-4429-b310-023e0dbcb6f1
-- title:
--   Sixth12One Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 12. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12OneNewtonBounds : Fin 5 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12OneNewtonCoefficients : Fin 5 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 10-10, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 12-21, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 23-30, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 32-72, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 8-9, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_a5.hex_bb.Def_DerivativeChainContinuation_Sixth12OneValidatedData
import Definitions.hex_14.hex_4c.Def_DerivativeChainContinuation_Sixth12OneValidatedShift
import Definitions.hex_0d.hex_70.Def_DerivativeChainContinuation_Sixth12OneValidatedNonzero
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators
theorem sixth12One_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖≤2 → ‖W t-sixth12OneP t‖≤1/100000000 ∧ sixth12G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x|≤2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 4 sixth12OneNewtonCoefficients sixth12OneNewtonBounds sixth12OneP sixth12OneQ
    sixth12G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth12OneNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth12OneC0
      unfold sixth12OneC0
      fun_prop
    · change Differentiable ℂ sixth12OneC1
      unfold sixth12OneC1
      fun_prop
    · change Differentiable ℂ sixth12OneC2
      unfold sixth12OneC2
      fun_prop
    · change Differentiable ℂ sixth12OneC3
      unfold sixth12OneC3
      fun_prop
    · change Differentiable ℂ sixth12OneC4
      unfold sixth12OneC4
      fun_prop
  · unfold sixth12OneP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth12One_bound_0 t ht
    · exact sixth12One_bound_1 t ht
    · exact sixth12One_bound_2 t ht
    · exact sixth12One_bound_3 t ht
    · exact sixth12One_bound_4 t ht
  · norm_num [sixth12OneNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth12OneNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth12OneNewtonCoefficients,sixth12OneC0,sixth12OneC1,sixth12OneC2,sixth12OneC3,sixth12OneC4,←Complex.ofReal_pow]
  · intro x
    simp [sixth12OneP,←Complex.ofReal_pow]
  · exact sixth12One_Q_nonzero
  · exact sixth12One_shift_identity
end DerivativeChainContinuation


