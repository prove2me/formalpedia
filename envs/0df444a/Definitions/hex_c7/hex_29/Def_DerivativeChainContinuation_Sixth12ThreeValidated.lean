-- Prove2me | Definitions.hex_c7.hex_29.Def_DerivativeChainContinuation_Sixth12ThreeValidated
-- name    : DerivativeChainContinuation_Sixth12ThreeValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:58:03.27896+00:00
-- url     : https://prove2.me/theorems/c729fde8-d499-4d35-8343-1252df2e6e22
-- title:
--   Sixth12Three Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 12. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12ThreeNewtonBounds : Fin 5 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12ThreeNewtonCoefficients : Fin 5 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeValidated.lean, lines 10-10, SHA-256 9fd69c79231939bb726ea0cc0c63f28715f97c3727f01676e50a6a953a00cd01. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeValidated.lean, lines 12-21, SHA-256 9fd69c79231939bb726ea0cc0c63f28715f97c3727f01676e50a6a953a00cd01. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeValidated.lean, lines 23-30, SHA-256 9fd69c79231939bb726ea0cc0c63f28715f97c3727f01676e50a6a953a00cd01. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeValidated.lean, lines 32-72, SHA-256 9fd69c79231939bb726ea0cc0c63f28715f97c3727f01676e50a6a953a00cd01. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeValidated.lean, lines 8-9, SHA-256 9fd69c79231939bb726ea0cc0c63f28715f97c3727f01676e50a6a953a00cd01. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_5a.hex_ec.Def_DerivativeChainContinuation_Sixth12ThreeBounds
import Definitions.hex_aa.hex_ab.Def_DerivativeChainContinuation_Sixth12ThreeIdentities
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators
noncomputable def sixth12ThreeNewtonCoefficients (j : Fin 5) : ℂ → ℂ :=
  ![sixth12ThreeC0,sixth12ThreeC1,sixth12ThreeC2,sixth12ThreeC3,sixth12ThreeC4] j
noncomputable def sixth12ThreeNewtonBounds : Fin 5 → ℝ := ![3/500000000,1/20,13,15,1]

theorem sixth12Three_shift_identity (t y : ℂ) :
    sixth12ThreeQ t*sixth12G t (sixth12ThreeP t+y)=y-polynomialContractionMap 4 sixth12ThreeNewtonCoefficients t y := by
  have h0:=sixth12Three_identity_0 t
  have h1:=sixth12Three_identity_1 t
  have h2:=sixth12Three_identity_2 t
  have h3:=sixth12Three_identity_3 t
  have h4:=sixth12Three_identity_4 t
  norm_num [polynomialContractionMap,sixth12ThreeNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth12G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3+y^4*h4

theorem sixth12Three_Q_nonzero (t : ℂ) (ht : ‖t‖≤2) : sixth12ThreeQ t≠0 := by
  intro h
  have hh:=sixth12Three_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth12ThreeC1 t=1 := by linear_combination hh
  have hb:=sixth12Three_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth12Three_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖≤2 → ‖W t-sixth12ThreeP t‖≤1/100000000 ∧ sixth12G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x|≤2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 4 sixth12ThreeNewtonCoefficients sixth12ThreeNewtonBounds sixth12ThreeP sixth12ThreeQ
    sixth12G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth12ThreeNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth12ThreeC0
      unfold sixth12ThreeC0
      fun_prop
    · change Differentiable ℂ sixth12ThreeC1
      unfold sixth12ThreeC1
      fun_prop
    · change Differentiable ℂ sixth12ThreeC2
      unfold sixth12ThreeC2
      fun_prop
    · change Differentiable ℂ sixth12ThreeC3
      unfold sixth12ThreeC3
      fun_prop
    · change Differentiable ℂ sixth12ThreeC4
      unfold sixth12ThreeC4
      fun_prop
  · unfold sixth12ThreeP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth12Three_bound_0 t ht
    · exact sixth12Three_bound_1 t ht
    · exact sixth12Three_bound_2 t ht
    · exact sixth12Three_bound_3 t ht
    · exact sixth12Three_bound_4 t ht
  · norm_num [sixth12ThreeNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth12ThreeNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth12ThreeNewtonCoefficients,sixth12ThreeC0,sixth12ThreeC1,sixth12ThreeC2,sixth12ThreeC3,sixth12ThreeC4,←Complex.ofReal_pow]
  · intro x
    simp [sixth12ThreeP,←Complex.ofReal_pow]
  · exact sixth12Three_Q_nonzero
  · exact sixth12Three_shift_identity

end DerivativeChainContinuation


