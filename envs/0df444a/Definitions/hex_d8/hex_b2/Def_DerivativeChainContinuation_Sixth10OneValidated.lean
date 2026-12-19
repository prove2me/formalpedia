-- Prove2me | Definitions.hex_d8.hex_b2.Def_DerivativeChainContinuation_Sixth10OneValidated
-- name    : DerivativeChainContinuation_Sixth10OneValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:21:42.396143+00:00
-- url     : https://prove2.me/theorems/d8b27775-4ea7-4ee0-9cad-d2c328141e03
-- title:
--   Sixth10One Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 10. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth10OneNewtonBounds : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10OneNewtonCoefficients : Fin 4 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10OneValidated.lean, lines 12-12, SHA-256 255c084336fc813f4a52d2b07a078982017098548877596ee3a2c4e27170aeb2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10OneValidated.lean, lines 14-22, SHA-256 255c084336fc813f4a52d2b07a078982017098548877596ee3a2c4e27170aeb2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10OneValidated.lean, lines 24-31, SHA-256 255c084336fc813f4a52d2b07a078982017098548877596ee3a2c4e27170aeb2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10OneValidated.lean, lines 33-69, SHA-256 255c084336fc813f4a52d2b07a078982017098548877596ee3a2c4e27170aeb2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10OneValidated.lean, lines 9-10, SHA-256 255c084336fc813f4a52d2b07a078982017098548877596ee3a2c4e27170aeb2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_c5.hex_85.Def_DerivativeChainContinuation_Sixth10OneBounds
import Definitions.hex_c9.hex_ad.Def_DerivativeChainContinuation_Sixth10OneData
import Definitions.hex_44.hex_6b.Def_DerivativeChainContinuation_Sixth10OneIdentities
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def sixth10OneNewtonCoefficients (j : Fin 4) : ℂ → ℂ :=
  ![sixth10OneC0,sixth10OneC1,sixth10OneC2,sixth10OneC3] j

noncomputable def sixth10OneNewtonBounds : Fin 4 → ℝ := ![1/1000000000,1/1000,2,1]

theorem sixth10One_shift_identity (t y : ℂ) :
    sixth10OneQ t*sixth10G t (sixth10OneP t+y)=y-polynomialContractionMap 3 sixth10OneNewtonCoefficients t y := by
  have h0 := sixth10One_identity_0 t
  have h1 := sixth10One_identity_1 t
  have h2 := sixth10One_identity_2 t
  have h3 := sixth10One_identity_3 t
  norm_num [polynomialContractionMap,sixth10OneNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth10G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3

theorem sixth10One_Q_nonzero (t : ℂ) (ht : ‖t‖ ≤ 2) : sixth10OneQ t ≠ 0 := by
  intro h
  have hh := sixth10One_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth10OneC1 t=1 := by linear_combination hh
  have hb := sixth10One_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth10One_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖ ≤ 2 → ‖W t-sixth10OneP t‖ ≤ 1/100000000 ∧ sixth10G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x| ≤ 2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 3 sixth10OneNewtonCoefficients sixth10OneNewtonBounds sixth10OneP sixth10OneQ
    sixth10G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth10OneNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth10OneC0
      unfold sixth10OneC0
      fun_prop
    · change Differentiable ℂ sixth10OneC1
      unfold sixth10OneC1
      fun_prop
    · change Differentiable ℂ sixth10OneC2
      unfold sixth10OneC2
      fun_prop
    · change Differentiable ℂ sixth10OneC3
      unfold sixth10OneC3
      fun_prop
  · unfold sixth10OneP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth10One_bound_0 t ht
    · exact sixth10One_bound_1 t ht
    · exact sixth10One_bound_2 t ht
    · exact sixth10One_bound_3 t ht
  · norm_num [sixth10OneNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth10OneNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth10OneNewtonCoefficients,sixth10OneC0,sixth10OneC1,sixth10OneC2,sixth10OneC3,← Complex.ofReal_pow]
  · intro x
    simp [sixth10OneP,← Complex.ofReal_pow]
  · exact sixth10One_Q_nonzero
  · exact sixth10One_shift_identity

end DerivativeChainContinuation


