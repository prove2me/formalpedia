-- Prove2me | Definitions.hex_d3.hex_e4.Def_DerivativeChainContinuation_Sixth9FastThreeValidated
-- name    : DerivativeChainContinuation_Sixth9FastThreeValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:01:12.477304+00:00
-- url     : https://prove2.me/theorems/d3e42767-5610-4643-acff-6d44b70252fd
-- title:
--   Sixth9Fast Three Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 9. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth9FastThreeNewtonBounds : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastThreeNewtonCoefficients : Fin 4 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeValidated.lean, lines 12-12, SHA-256 ede349f72614bc201d11704097c0e80683174b518e58b09ed5d74e88ddf10a69. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeValidated.lean, lines 14-22, SHA-256 ede349f72614bc201d11704097c0e80683174b518e58b09ed5d74e88ddf10a69. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeValidated.lean, lines 24-31, SHA-256 ede349f72614bc201d11704097c0e80683174b518e58b09ed5d74e88ddf10a69. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeValidated.lean, lines 33-69, SHA-256 ede349f72614bc201d11704097c0e80683174b518e58b09ed5d74e88ddf10a69. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeValidated.lean, lines 9-10, SHA-256 ede349f72614bc201d11704097c0e80683174b518e58b09ed5d74e88ddf10a69. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_b9.hex_86.Def_DerivativeChainContinuation_Sixth9FastThreeBounds
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_4d.hex_a6.Def_DerivativeChainContinuation_Sixth9FastThreeIdentities
import Definitions.hex_08.hex_5e.Def_DerivativeChainContinuation_Sixth9InversePolynomial
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def sixth9FastThreeNewtonCoefficients (j : Fin 4) : ℂ → ℂ :=
  ![sixth9FastThreeC0,sixth9FastThreeC1,sixth9FastThreeC2,sixth9FastThreeC3] j

noncomputable def sixth9FastThreeNewtonBounds : Fin 4 → ℝ := ![1/1000000000,1/1000,1,1]

theorem sixth9FastThree_shift_identity (t y : ℂ) :
    sixth9FastThreeQ t*sixth9G t (sixth9FastThreeP t+y)=y-polynomialContractionMap 3 sixth9FastThreeNewtonCoefficients t y := by
  have h0 := sixth9FastThree_identity_0 t
  have h1 := sixth9FastThree_identity_1 t
  have h2 := sixth9FastThree_identity_2 t
  have h3 := sixth9FastThree_identity_3 t
  norm_num [polynomialContractionMap,sixth9FastThreeNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth9G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3

theorem sixth9FastThree_Q_nonzero (t : ℂ) (ht : ‖t‖ ≤ 2) : sixth9FastThreeQ t ≠ 0 := by
  intro h
  have hh := sixth9FastThree_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth9FastThreeC1 t=1 := by linear_combination hh
  have hb := sixth9FastThree_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth9FastThree_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖ ≤ 2 → ‖W t-sixth9FastThreeP t‖ ≤ 1/100000000 ∧ sixth9G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x| ≤ 2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 3 sixth9FastThreeNewtonCoefficients sixth9FastThreeNewtonBounds sixth9FastThreeP sixth9FastThreeQ
    sixth9G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth9FastThreeNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth9FastThreeC0
      unfold sixth9FastThreeC0
      fun_prop
    · change Differentiable ℂ sixth9FastThreeC1
      unfold sixth9FastThreeC1
      fun_prop
    · change Differentiable ℂ sixth9FastThreeC2
      unfold sixth9FastThreeC2
      fun_prop
    · change Differentiable ℂ sixth9FastThreeC3
      unfold sixth9FastThreeC3
      fun_prop
  · unfold sixth9FastThreeP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth9FastThree_bound_0 t ht
    · exact sixth9FastThree_bound_1 t ht
    · exact sixth9FastThree_bound_2 t ht
    · exact sixth9FastThree_bound_3 t ht
  · norm_num [sixth9FastThreeNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth9FastThreeNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth9FastThreeNewtonCoefficients,sixth9FastThreeC0,sixth9FastThreeC1,sixth9FastThreeC2,sixth9FastThreeC3,← Complex.ofReal_pow]
  · intro x
    simp [sixth9FastThreeP,← Complex.ofReal_pow]
  · exact sixth9FastThree_Q_nonzero
  · exact sixth9FastThree_shift_identity

end DerivativeChainContinuation


