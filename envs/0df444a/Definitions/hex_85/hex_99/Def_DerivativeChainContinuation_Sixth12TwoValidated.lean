-- Prove2me | Definitions.hex_85.hex_99.Def_DerivativeChainContinuation_Sixth12TwoValidated
-- name    : DerivativeChainContinuation_Sixth12TwoValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:49:03.220417+00:00
-- url     : https://prove2.me/theorems/8599ab07-d8d9-4e2e-abe9-9da95f7783bb
-- title:
--   Sixth12Two Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 12. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12TwoNewtonBounds : Fin 5 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12TwoNewtonCoefficients : Fin 5 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoValidated.lean, lines 10-10, SHA-256 26df5f7cae36af60239ae1afeab6d3174b8a2f762c370e9330bb07be777fb8b9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoValidated.lean, lines 12-21, SHA-256 26df5f7cae36af60239ae1afeab6d3174b8a2f762c370e9330bb07be777fb8b9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoValidated.lean, lines 23-30, SHA-256 26df5f7cae36af60239ae1afeab6d3174b8a2f762c370e9330bb07be777fb8b9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoValidated.lean, lines 32-72, SHA-256 26df5f7cae36af60239ae1afeab6d3174b8a2f762c370e9330bb07be777fb8b9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoValidated.lean, lines 8-9, SHA-256 26df5f7cae36af60239ae1afeab6d3174b8a2f762c370e9330bb07be777fb8b9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
import Definitions.hex_61.hex_9a.Def_DerivativeChainContinuation_Sixth12TwoBounds
import Definitions.hex_1c.hex_e7.Def_DerivativeChainContinuation_Sixth12TwoData
import Definitions.hex_c1.hex_ce.Def_DerivativeChainContinuation_Sixth12TwoIdentities
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators
noncomputable def sixth12TwoNewtonCoefficients (j : Fin 5) : ℂ → ℂ :=
  ![sixth12TwoC0,sixth12TwoC1,sixth12TwoC2,sixth12TwoC3,sixth12TwoC4] j
noncomputable def sixth12TwoNewtonBounds : Fin 5 → ℝ := ![3/500000000,1/20,13,15,1]

theorem sixth12Two_shift_identity (t y : ℂ) :
    sixth12TwoQ t*sixth12G t (sixth12TwoP t+y)=y-polynomialContractionMap 4 sixth12TwoNewtonCoefficients t y := by
  have h0:=sixth12Two_identity_0 t
  have h1:=sixth12Two_identity_1 t
  have h2:=sixth12Two_identity_2 t
  have h3:=sixth12Two_identity_3 t
  have h4:=sixth12Two_identity_4 t
  norm_num [polynomialContractionMap,sixth12TwoNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth12G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3+y^4*h4

theorem sixth12Two_Q_nonzero (t : ℂ) (ht : ‖t‖≤2) : sixth12TwoQ t≠0 := by
  intro h
  have hh:=sixth12Two_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth12TwoC1 t=1 := by linear_combination hh
  have hb:=sixth12Two_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth12Two_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖≤2 → ‖W t-sixth12TwoP t‖≤1/100000000 ∧ sixth12G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x|≤2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 4 sixth12TwoNewtonCoefficients sixth12TwoNewtonBounds sixth12TwoP sixth12TwoQ
    sixth12G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth12TwoNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth12TwoC0
      unfold sixth12TwoC0
      fun_prop
    · change Differentiable ℂ sixth12TwoC1
      unfold sixth12TwoC1
      fun_prop
    · change Differentiable ℂ sixth12TwoC2
      unfold sixth12TwoC2
      fun_prop
    · change Differentiable ℂ sixth12TwoC3
      unfold sixth12TwoC3
      fun_prop
    · change Differentiable ℂ sixth12TwoC4
      unfold sixth12TwoC4
      fun_prop
  · unfold sixth12TwoP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth12Two_bound_0 t ht
    · exact sixth12Two_bound_1 t ht
    · exact sixth12Two_bound_2 t ht
    · exact sixth12Two_bound_3 t ht
    · exact sixth12Two_bound_4 t ht
  · norm_num [sixth12TwoNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth12TwoNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth12TwoNewtonCoefficients,sixth12TwoC0,sixth12TwoC1,sixth12TwoC2,sixth12TwoC3,sixth12TwoC4,←Complex.ofReal_pow]
  · intro x
    simp [sixth12TwoP,←Complex.ofReal_pow]
  · exact sixth12Two_Q_nonzero
  · exact sixth12Two_shift_identity

end DerivativeChainContinuation


