-- Prove2me | Definitions.hex_b0.hex_a2.Def_DerivativeChainContinuation_Sixth10ThreeValidated
-- name    : DerivativeChainContinuation_Sixth10ThreeValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:49:02.176645+00:00
-- url     : https://prove2.me/theorems/b0a2d98a-b538-4e29-b870-d68bb9b40be8
-- title:
--   Sixth10Three Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 10. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth10ThreeNewtonBounds : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10ThreeNewtonCoefficients : Fin 4 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeValidated.lean, lines 12-12, SHA-256 df92747ecd19a21db4d405e864f3936217fdbb316930c5f5aee8f34aec9f0e9a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeValidated.lean, lines 14-22, SHA-256 df92747ecd19a21db4d405e864f3936217fdbb316930c5f5aee8f34aec9f0e9a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeValidated.lean, lines 24-31, SHA-256 df92747ecd19a21db4d405e864f3936217fdbb316930c5f5aee8f34aec9f0e9a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeValidated.lean, lines 33-69, SHA-256 df92747ecd19a21db4d405e864f3936217fdbb316930c5f5aee8f34aec9f0e9a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeValidated.lean, lines 9-10, SHA-256 df92747ecd19a21db4d405e864f3936217fdbb316930c5f5aee8f34aec9f0e9a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_0e.hex_26.Def_DerivativeChainContinuation_Sixth10ThreeBounds
import Definitions.hex_56.hex_8a.Def_DerivativeChainContinuation_Sixth10ThreeData
import Definitions.hex_55.hex_b0.Def_DerivativeChainContinuation_Sixth10ThreeIdentities
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def sixth10ThreeNewtonCoefficients (j : Fin 4) : ℂ → ℂ :=
  ![sixth10ThreeC0,sixth10ThreeC1,sixth10ThreeC2,sixth10ThreeC3] j

noncomputable def sixth10ThreeNewtonBounds : Fin 4 → ℝ := ![1/1000000000,1/1000,2,1]

theorem sixth10Three_shift_identity (t y : ℂ) :
    sixth10ThreeQ t*sixth10G t (sixth10ThreeP t+y)=y-polynomialContractionMap 3 sixth10ThreeNewtonCoefficients t y := by
  have h0 := sixth10Three_identity_0 t
  have h1 := sixth10Three_identity_1 t
  have h2 := sixth10Three_identity_2 t
  have h3 := sixth10Three_identity_3 t
  norm_num [polynomialContractionMap,sixth10ThreeNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth10G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3

theorem sixth10Three_Q_nonzero (t : ℂ) (ht : ‖t‖ ≤ 2) : sixth10ThreeQ t ≠ 0 := by
  intro h
  have hh := sixth10Three_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth10ThreeC1 t=1 := by linear_combination hh
  have hb := sixth10Three_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth10Three_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖ ≤ 2 → ‖W t-sixth10ThreeP t‖ ≤ 1/100000000 ∧ sixth10G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x| ≤ 2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 3 sixth10ThreeNewtonCoefficients sixth10ThreeNewtonBounds sixth10ThreeP sixth10ThreeQ
    sixth10G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth10ThreeNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth10ThreeC0
      unfold sixth10ThreeC0
      fun_prop
    · change Differentiable ℂ sixth10ThreeC1
      unfold sixth10ThreeC1
      fun_prop
    · change Differentiable ℂ sixth10ThreeC2
      unfold sixth10ThreeC2
      fun_prop
    · change Differentiable ℂ sixth10ThreeC3
      unfold sixth10ThreeC3
      fun_prop
  · unfold sixth10ThreeP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth10Three_bound_0 t ht
    · exact sixth10Three_bound_1 t ht
    · exact sixth10Three_bound_2 t ht
    · exact sixth10Three_bound_3 t ht
  · norm_num [sixth10ThreeNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth10ThreeNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth10ThreeNewtonCoefficients,sixth10ThreeC0,sixth10ThreeC1,sixth10ThreeC2,sixth10ThreeC3,← Complex.ofReal_pow]
  · intro x
    simp [sixth10ThreeP,← Complex.ofReal_pow]
  · exact sixth10Three_Q_nonzero
  · exact sixth10Three_shift_identity

end DerivativeChainContinuation


