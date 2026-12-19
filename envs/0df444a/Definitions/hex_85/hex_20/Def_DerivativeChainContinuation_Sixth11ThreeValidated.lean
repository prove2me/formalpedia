-- Prove2me | Definitions.hex_85.hex_20.Def_DerivativeChainContinuation_Sixth11ThreeValidated
-- name    : DerivativeChainContinuation_Sixth11ThreeValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:00:39.808559+00:00
-- url     : https://prove2.me/theorems/8520ddbf-af0e-4291-af83-cc5c1a0da163
-- title:
--   Sixth11Three Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 11. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11ThreeNewtonBounds : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11ThreeNewtonCoefficients : Fin 4 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeValidated.lean, lines 12-12, SHA-256 c00b5232aea4da4c344c8b237a108c6c54c73275d93f557ccfe97b73f4ee07bd. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeValidated.lean, lines 14-22, SHA-256 c00b5232aea4da4c344c8b237a108c6c54c73275d93f557ccfe97b73f4ee07bd. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeValidated.lean, lines 24-31, SHA-256 c00b5232aea4da4c344c8b237a108c6c54c73275d93f557ccfe97b73f4ee07bd. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeValidated.lean, lines 33-69, SHA-256 c00b5232aea4da4c344c8b237a108c6c54c73275d93f557ccfe97b73f4ee07bd. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeValidated.lean, lines 9-10, SHA-256 c00b5232aea4da4c344c8b237a108c6c54c73275d93f557ccfe97b73f4ee07bd. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_3a.hex_b6.Def_DerivativeChainContinuation_Sixth11ThreeBounds
import Definitions.hex_ee.hex_73.Def_DerivativeChainContinuation_Sixth11ThreeData
import Definitions.hex_43.hex_84.Def_DerivativeChainContinuation_Sixth11ThreeIdentities
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def sixth11ThreeNewtonCoefficients (j : Fin 4) : ℂ → ℂ :=
  ![sixth11ThreeC0,sixth11ThreeC1,sixth11ThreeC2,sixth11ThreeC3] j

noncomputable def sixth11ThreeNewtonBounds : Fin 4 → ℝ := ![1/1000000000,1/20,6,2]

theorem sixth11Three_shift_identity (t y : ℂ) :
    sixth11ThreeQ t*sixth11G t (sixth11ThreeP t+y)=y-polynomialContractionMap 3 sixth11ThreeNewtonCoefficients t y := by
  have h0 := sixth11Three_identity_0 t
  have h1 := sixth11Three_identity_1 t
  have h2 := sixth11Three_identity_2 t
  have h3 := sixth11Three_identity_3 t
  norm_num [polynomialContractionMap,sixth11ThreeNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth11G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3

theorem sixth11Three_Q_nonzero (t : ℂ) (ht : ‖t‖ ≤ 2) : sixth11ThreeQ t ≠ 0 := by
  intro h
  have hh := sixth11Three_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth11ThreeC1 t=1 := by linear_combination hh
  have hb := sixth11Three_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth11Three_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖ ≤ 2 → ‖W t-sixth11ThreeP t‖ ≤ 1/100000000 ∧ sixth11G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x| ≤ 2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 3 sixth11ThreeNewtonCoefficients sixth11ThreeNewtonBounds sixth11ThreeP sixth11ThreeQ
    sixth11G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth11ThreeNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth11ThreeC0
      unfold sixth11ThreeC0
      fun_prop
    · change Differentiable ℂ sixth11ThreeC1
      unfold sixth11ThreeC1
      fun_prop
    · change Differentiable ℂ sixth11ThreeC2
      unfold sixth11ThreeC2
      fun_prop
    · change Differentiable ℂ sixth11ThreeC3
      unfold sixth11ThreeC3
      fun_prop
  · unfold sixth11ThreeP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth11Three_bound_0 t ht
    · exact sixth11Three_bound_1 t ht
    · exact sixth11Three_bound_2 t ht
    · exact sixth11Three_bound_3 t ht
  · norm_num [sixth11ThreeNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth11ThreeNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth11ThreeNewtonCoefficients,sixth11ThreeC0,sixth11ThreeC1,sixth11ThreeC2,sixth11ThreeC3,← Complex.ofReal_pow]
  · intro x
    simp [sixth11ThreeP,← Complex.ofReal_pow]
  · exact sixth11Three_Q_nonzero
  · exact sixth11Three_shift_identity

end DerivativeChainContinuation


