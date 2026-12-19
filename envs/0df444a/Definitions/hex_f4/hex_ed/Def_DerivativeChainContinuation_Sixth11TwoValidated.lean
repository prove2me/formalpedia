-- Prove2me | Definitions.hex_f4.hex_ed.Def_DerivativeChainContinuation_Sixth11TwoValidated
-- name    : DerivativeChainContinuation_Sixth11TwoValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:02:50.815006+00:00
-- url     : https://prove2.me/theorems/f4ed9fcb-eee5-479c-b8f1-b779dae65c11
-- title:
--   Sixth11Two Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 11. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11TwoNewtonBounds : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11TwoNewtonCoefficients : Fin 4 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoValidated.lean, lines 12-12, SHA-256 9e455a4fda9c7240202218e5ada8c1f00b6401ec1c772da5b5e90a13551a39e2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoValidated.lean, lines 14-22, SHA-256 9e455a4fda9c7240202218e5ada8c1f00b6401ec1c772da5b5e90a13551a39e2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoValidated.lean, lines 24-31, SHA-256 9e455a4fda9c7240202218e5ada8c1f00b6401ec1c772da5b5e90a13551a39e2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoValidated.lean, lines 33-69, SHA-256 9e455a4fda9c7240202218e5ada8c1f00b6401ec1c772da5b5e90a13551a39e2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoValidated.lean, lines 9-10, SHA-256 9e455a4fda9c7240202218e5ada8c1f00b6401ec1c772da5b5e90a13551a39e2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_93.hex_89.Def_DerivativeChainContinuation_Sixth11TwoBounds
import Definitions.hex_6c.hex_bc.Def_DerivativeChainContinuation_Sixth11TwoData
import Definitions.hex_fd.hex_17.Def_DerivativeChainContinuation_Sixth11TwoIdentities
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def sixth11TwoNewtonCoefficients (j : Fin 4) : ℂ → ℂ :=
  ![sixth11TwoC0,sixth11TwoC1,sixth11TwoC2,sixth11TwoC3] j

noncomputable def sixth11TwoNewtonBounds : Fin 4 → ℝ := ![1/1000000000,1/20,6,2]

theorem sixth11Two_shift_identity (t y : ℂ) :
    sixth11TwoQ t*sixth11G t (sixth11TwoP t+y)=y-polynomialContractionMap 3 sixth11TwoNewtonCoefficients t y := by
  have h0 := sixth11Two_identity_0 t
  have h1 := sixth11Two_identity_1 t
  have h2 := sixth11Two_identity_2 t
  have h3 := sixth11Two_identity_3 t
  norm_num [polynomialContractionMap,sixth11TwoNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth11G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3

theorem sixth11Two_Q_nonzero (t : ℂ) (ht : ‖t‖ ≤ 2) : sixth11TwoQ t ≠ 0 := by
  intro h
  have hh := sixth11Two_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth11TwoC1 t=1 := by linear_combination hh
  have hb := sixth11Two_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth11Two_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖ ≤ 2 → ‖W t-sixth11TwoP t‖ ≤ 1/100000000 ∧ sixth11G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x| ≤ 2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 3 sixth11TwoNewtonCoefficients sixth11TwoNewtonBounds sixth11TwoP sixth11TwoQ
    sixth11G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth11TwoNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth11TwoC0
      unfold sixth11TwoC0
      fun_prop
    · change Differentiable ℂ sixth11TwoC1
      unfold sixth11TwoC1
      fun_prop
    · change Differentiable ℂ sixth11TwoC2
      unfold sixth11TwoC2
      fun_prop
    · change Differentiable ℂ sixth11TwoC3
      unfold sixth11TwoC3
      fun_prop
  · unfold sixth11TwoP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth11Two_bound_0 t ht
    · exact sixth11Two_bound_1 t ht
    · exact sixth11Two_bound_2 t ht
    · exact sixth11Two_bound_3 t ht
  · norm_num [sixth11TwoNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth11TwoNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth11TwoNewtonCoefficients,sixth11TwoC0,sixth11TwoC1,sixth11TwoC2,sixth11TwoC3,← Complex.ofReal_pow]
  · intro x
    simp [sixth11TwoP,← Complex.ofReal_pow]
  · exact sixth11Two_Q_nonzero
  · exact sixth11Two_shift_identity

end DerivativeChainContinuation


