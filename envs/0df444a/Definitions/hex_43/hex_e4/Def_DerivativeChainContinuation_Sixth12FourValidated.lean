-- Prove2me | Definitions.hex_43.hex_e4.Def_DerivativeChainContinuation_Sixth12FourValidated
-- name    : DerivativeChainContinuation_Sixth12FourValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:34:15.94435+00:00
-- url     : https://prove2.me/theorems/43e45151-d334-4833-805d-20a6f4f3a282
-- title:
--   Sixth12Four Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 12. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12FourNewtonBounds : Fin 5 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12FourNewtonCoefficients : Fin 5 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourValidated.lean, lines 10-10, SHA-256 c5cd8f0997ef284cf0939748733d1d5cd7e3560b45d79e6e8c0a037c843d6100. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourValidated.lean, lines 12-21, SHA-256 c5cd8f0997ef284cf0939748733d1d5cd7e3560b45d79e6e8c0a037c843d6100. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourValidated.lean, lines 23-30, SHA-256 c5cd8f0997ef284cf0939748733d1d5cd7e3560b45d79e6e8c0a037c843d6100. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourValidated.lean, lines 32-72, SHA-256 c5cd8f0997ef284cf0939748733d1d5cd7e3560b45d79e6e8c0a037c843d6100. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourValidated.lean, lines 8-9, SHA-256 c5cd8f0997ef284cf0939748733d1d5cd7e3560b45d79e6e8c0a037c843d6100. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_a6.hex_ad.Def_DerivativeChainContinuation_Sixth12FourBounds
import Definitions.hex_b1.hex_cc.Def_DerivativeChainContinuation_Sixth12FourIdentities
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators
noncomputable def sixth12FourNewtonCoefficients (j : Fin 5) : ℂ → ℂ :=
  ![sixth12FourC0,sixth12FourC1,sixth12FourC2,sixth12FourC3,sixth12FourC4] j
noncomputable def sixth12FourNewtonBounds : Fin 5 → ℝ := ![3/500000000,1/20,13,15,1]

theorem sixth12Four_shift_identity (t y : ℂ) :
    sixth12FourQ t*sixth12G t (sixth12FourP t+y)=y-polynomialContractionMap 4 sixth12FourNewtonCoefficients t y := by
  have h0:=sixth12Four_identity_0 t
  have h1:=sixth12Four_identity_1 t
  have h2:=sixth12Four_identity_2 t
  have h3:=sixth12Four_identity_3 t
  have h4:=sixth12Four_identity_4 t
  norm_num [polynomialContractionMap,sixth12FourNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth12G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3+y^4*h4

theorem sixth12Four_Q_nonzero (t : ℂ) (ht : ‖t‖≤2) : sixth12FourQ t≠0 := by
  intro h
  have hh:=sixth12Four_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth12FourC1 t=1 := by linear_combination hh
  have hb:=sixth12Four_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth12Four_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖≤2 → ‖W t-sixth12FourP t‖≤1/100000000 ∧ sixth12G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x|≤2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 4 sixth12FourNewtonCoefficients sixth12FourNewtonBounds sixth12FourP sixth12FourQ
    sixth12G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth12FourNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth12FourC0
      unfold sixth12FourC0
      fun_prop
    · change Differentiable ℂ sixth12FourC1
      unfold sixth12FourC1
      fun_prop
    · change Differentiable ℂ sixth12FourC2
      unfold sixth12FourC2
      fun_prop
    · change Differentiable ℂ sixth12FourC3
      unfold sixth12FourC3
      fun_prop
    · change Differentiable ℂ sixth12FourC4
      unfold sixth12FourC4
      fun_prop
  · unfold sixth12FourP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth12Four_bound_0 t ht
    · exact sixth12Four_bound_1 t ht
    · exact sixth12Four_bound_2 t ht
    · exact sixth12Four_bound_3 t ht
    · exact sixth12Four_bound_4 t ht
  · norm_num [sixth12FourNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth12FourNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth12FourNewtonCoefficients,sixth12FourC0,sixth12FourC1,sixth12FourC2,sixth12FourC3,sixth12FourC4,←Complex.ofReal_pow]
  · intro x
    simp [sixth12FourP,←Complex.ofReal_pow]
  · exact sixth12Four_Q_nonzero
  · exact sixth12Four_shift_identity

end DerivativeChainContinuation


