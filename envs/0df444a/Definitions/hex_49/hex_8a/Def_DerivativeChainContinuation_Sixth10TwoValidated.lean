-- Prove2me | Definitions.hex_49.hex_8a.Def_DerivativeChainContinuation_Sixth10TwoValidated
-- name    : DerivativeChainContinuation_Sixth10TwoValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:45:48.206318+00:00
-- url     : https://prove2.me/theorems/498adcc6-5bb4-4fa1-8cc3-d77eb680db9a
-- title:
--   Sixth10Two Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 10. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth10TwoNewtonBounds : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10TwoNewtonCoefficients : Fin 4 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoValidated.lean, lines 12-12, SHA-256 23e37bdd1c99d54b7100117164a356074cc2e3aa319c9a9161d96c4e4cd58922. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoValidated.lean, lines 14-22, SHA-256 23e37bdd1c99d54b7100117164a356074cc2e3aa319c9a9161d96c4e4cd58922. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoValidated.lean, lines 24-31, SHA-256 23e37bdd1c99d54b7100117164a356074cc2e3aa319c9a9161d96c4e4cd58922. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoValidated.lean, lines 33-69, SHA-256 23e37bdd1c99d54b7100117164a356074cc2e3aa319c9a9161d96c4e4cd58922. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoValidated.lean, lines 9-10, SHA-256 23e37bdd1c99d54b7100117164a356074cc2e3aa319c9a9161d96c4e4cd58922. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_b1.hex_62.Def_DerivativeChainContinuation_Sixth10TwoBounds
import Definitions.hex_31.hex_c6.Def_DerivativeChainContinuation_Sixth10TwoData
import Definitions.hex_20.hex_c6.Def_DerivativeChainContinuation_Sixth10TwoIdentities
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def sixth10TwoNewtonCoefficients (j : Fin 4) : ℂ → ℂ :=
  ![sixth10TwoC0,sixth10TwoC1,sixth10TwoC2,sixth10TwoC3] j

noncomputable def sixth10TwoNewtonBounds : Fin 4 → ℝ := ![1/1000000000,1/1000,2,1]

theorem sixth10Two_shift_identity (t y : ℂ) :
    sixth10TwoQ t*sixth10G t (sixth10TwoP t+y)=y-polynomialContractionMap 3 sixth10TwoNewtonCoefficients t y := by
  have h0 := sixth10Two_identity_0 t
  have h1 := sixth10Two_identity_1 t
  have h2 := sixth10Two_identity_2 t
  have h3 := sixth10Two_identity_3 t
  norm_num [polynomialContractionMap,sixth10TwoNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth10G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3

theorem sixth10Two_Q_nonzero (t : ℂ) (ht : ‖t‖ ≤ 2) : sixth10TwoQ t ≠ 0 := by
  intro h
  have hh := sixth10Two_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth10TwoC1 t=1 := by linear_combination hh
  have hb := sixth10Two_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth10Two_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖ ≤ 2 → ‖W t-sixth10TwoP t‖ ≤ 1/100000000 ∧ sixth10G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x| ≤ 2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 3 sixth10TwoNewtonCoefficients sixth10TwoNewtonBounds sixth10TwoP sixth10TwoQ
    sixth10G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth10TwoNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth10TwoC0
      unfold sixth10TwoC0
      fun_prop
    · change Differentiable ℂ sixth10TwoC1
      unfold sixth10TwoC1
      fun_prop
    · change Differentiable ℂ sixth10TwoC2
      unfold sixth10TwoC2
      fun_prop
    · change Differentiable ℂ sixth10TwoC3
      unfold sixth10TwoC3
      fun_prop
  · unfold sixth10TwoP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth10Two_bound_0 t ht
    · exact sixth10Two_bound_1 t ht
    · exact sixth10Two_bound_2 t ht
    · exact sixth10Two_bound_3 t ht
  · norm_num [sixth10TwoNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth10TwoNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth10TwoNewtonCoefficients,sixth10TwoC0,sixth10TwoC1,sixth10TwoC2,sixth10TwoC3,← Complex.ofReal_pow]
  · intro x
    simp [sixth10TwoP,← Complex.ofReal_pow]
  · exact sixth10Two_Q_nonzero
  · exact sixth10Two_shift_identity

end DerivativeChainContinuation


