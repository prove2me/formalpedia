-- Prove2me | Definitions.hex_d5.hex_f6.Def_DerivativeChainContinuation_Sixth9FastTwoValidated
-- name    : DerivativeChainContinuation_Sixth9FastTwoValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:59:49.19581+00:00
-- url     : https://prove2.me/theorems/d5f6980f-817e-4739-9437-84212c62a1f5
-- title:
--   Sixth9Fast Two Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 9. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth9FastTwoNewtonBounds : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastTwoNewtonCoefficients : Fin 4 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoValidated.lean, lines 12-12, SHA-256 09e27eea27e6861e94e5479f78e7ac052ca77dcff0d44ff89494a6c0df4223ad. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoValidated.lean, lines 14-22, SHA-256 09e27eea27e6861e94e5479f78e7ac052ca77dcff0d44ff89494a6c0df4223ad. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoValidated.lean, lines 24-31, SHA-256 09e27eea27e6861e94e5479f78e7ac052ca77dcff0d44ff89494a6c0df4223ad. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoValidated.lean, lines 33-69, SHA-256 09e27eea27e6861e94e5479f78e7ac052ca77dcff0d44ff89494a6c0df4223ad. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoValidated.lean, lines 9-10, SHA-256 09e27eea27e6861e94e5479f78e7ac052ca77dcff0d44ff89494a6c0df4223ad. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_6f.hex_b1.Def_DerivativeChainContinuation_Sixth9FastTwoBounds
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_d8.hex_6b.Def_DerivativeChainContinuation_Sixth9FastTwoIdentities
import Definitions.hex_08.hex_5e.Def_DerivativeChainContinuation_Sixth9InversePolynomial
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def sixth9FastTwoNewtonCoefficients (j : Fin 4) : ℂ → ℂ :=
  ![sixth9FastTwoC0,sixth9FastTwoC1,sixth9FastTwoC2,sixth9FastTwoC3] j

noncomputable def sixth9FastTwoNewtonBounds : Fin 4 → ℝ := ![1/1000000000,1/1000,1,1]

theorem sixth9FastTwo_shift_identity (t y : ℂ) :
    sixth9FastTwoQ t*sixth9G t (sixth9FastTwoP t+y)=y-polynomialContractionMap 3 sixth9FastTwoNewtonCoefficients t y := by
  have h0 := sixth9FastTwo_identity_0 t
  have h1 := sixth9FastTwo_identity_1 t
  have h2 := sixth9FastTwo_identity_2 t
  have h3 := sixth9FastTwo_identity_3 t
  norm_num [polynomialContractionMap,sixth9FastTwoNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth9G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3

theorem sixth9FastTwo_Q_nonzero (t : ℂ) (ht : ‖t‖ ≤ 2) : sixth9FastTwoQ t ≠ 0 := by
  intro h
  have hh := sixth9FastTwo_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth9FastTwoC1 t=1 := by linear_combination hh
  have hb := sixth9FastTwo_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth9FastTwo_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖ ≤ 2 → ‖W t-sixth9FastTwoP t‖ ≤ 1/100000000 ∧ sixth9G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x| ≤ 2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 3 sixth9FastTwoNewtonCoefficients sixth9FastTwoNewtonBounds sixth9FastTwoP sixth9FastTwoQ
    sixth9G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth9FastTwoNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth9FastTwoC0
      unfold sixth9FastTwoC0
      fun_prop
    · change Differentiable ℂ sixth9FastTwoC1
      unfold sixth9FastTwoC1
      fun_prop
    · change Differentiable ℂ sixth9FastTwoC2
      unfold sixth9FastTwoC2
      fun_prop
    · change Differentiable ℂ sixth9FastTwoC3
      unfold sixth9FastTwoC3
      fun_prop
  · unfold sixth9FastTwoP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth9FastTwo_bound_0 t ht
    · exact sixth9FastTwo_bound_1 t ht
    · exact sixth9FastTwo_bound_2 t ht
    · exact sixth9FastTwo_bound_3 t ht
  · norm_num [sixth9FastTwoNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth9FastTwoNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth9FastTwoNewtonCoefficients,sixth9FastTwoC0,sixth9FastTwoC1,sixth9FastTwoC2,sixth9FastTwoC3,← Complex.ofReal_pow]
  · intro x
    simp [sixth9FastTwoP,← Complex.ofReal_pow]
  · exact sixth9FastTwo_Q_nonzero
  · exact sixth9FastTwo_shift_identity

end DerivativeChainContinuation


