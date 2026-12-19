-- Prove2me | Definitions.hex_4b.hex_38.Def_DerivativeChainContinuation_Sixth11OneValidated
-- name    : DerivativeChainContinuation_Sixth11OneValidated
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:01:57.106219+00:00
-- url     : https://prove2.me/theorems/4b38d9c2-e414-4b1e-89cf-965b5f55ae4a
-- title:
--   Sixth11One Validated definitions
-- statement:
--   Newton coefficient functions and fixed real bounds used in the validation of an inverse branch at derivative row 11. Existence and error guarantees belong to the separately proved validation results.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11OneNewtonBounds : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11OneNewtonCoefficients : Fin 4 → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneValidated.lean, lines 12-12, SHA-256 ffda38bb4b2b6b49ef6b348e987a3d48525c6034105851d43cf5a6c61ccc823a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneValidated.lean, lines 14-22, SHA-256 ffda38bb4b2b6b49ef6b348e987a3d48525c6034105851d43cf5a6c61ccc823a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneValidated.lean, lines 24-31, SHA-256 ffda38bb4b2b6b49ef6b348e987a3d48525c6034105851d43cf5a6c61ccc823a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneValidated.lean, lines 33-69, SHA-256 ffda38bb4b2b6b49ef6b348e987a3d48525c6034105851d43cf5a6c61ccc823a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneValidated.lean, lines 9-10, SHA-256 ffda38bb4b2b6b49ef6b348e987a3d48525c6034105851d43cf5a6c61ccc823a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_26.hex_9d.Def_DerivativeChainContinuation_Sixth11OneBounds
import Definitions.hex_85.hex_45.Def_DerivativeChainContinuation_Sixth11OneData
import Definitions.hex_65.hex_51.Def_DerivativeChainContinuation_Sixth11OneIdentities
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def sixth11OneNewtonCoefficients (j : Fin 4) : ℂ → ℂ :=
  ![sixth11OneC0,sixth11OneC1,sixth11OneC2,sixth11OneC3] j

noncomputable def sixth11OneNewtonBounds : Fin 4 → ℝ := ![1/1000000000,1/20,6,2]

theorem sixth11One_shift_identity (t y : ℂ) :
    sixth11OneQ t*sixth11G t (sixth11OneP t+y)=y-polynomialContractionMap 3 sixth11OneNewtonCoefficients t y := by
  have h0 := sixth11One_identity_0 t
  have h1 := sixth11One_identity_1 t
  have h2 := sixth11One_identity_2 t
  have h3 := sixth11One_identity_3 t
  norm_num [polynomialContractionMap,sixth11OneNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth11G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3

theorem sixth11One_Q_nonzero (t : ℂ) (ht : ‖t‖ ≤ 2) : sixth11OneQ t ≠ 0 := by
  intro h
  have hh := sixth11One_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth11OneC1 t=1 := by linear_combination hh
  have hb := sixth11One_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb

theorem sixth11One_validated_inverse :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖ ≤ 2 → ‖W t-sixth11OneP t‖ ≤ 1/100000000 ∧ sixth11G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 2) ∧
      ∀ x : ℝ,|x| ≤ 2 → (W (x:ℂ)).im=0 := by
  apply validated_polynomial_branch 3 sixth11OneNewtonCoefficients sixth11OneNewtonBounds sixth11OneP sixth11OneQ
    sixth11G 2 (1/100000000) (by norm_num) (by norm_num)
  · intro j; fin_cases j <;> norm_num [sixth11OneNewtonBounds]
  · intro j
    fin_cases j
    · change Differentiable ℂ sixth11OneC0
      unfold sixth11OneC0
      fun_prop
    · change Differentiable ℂ sixth11OneC1
      unfold sixth11OneC1
      fun_prop
    · change Differentiable ℂ sixth11OneC2
      unfold sixth11OneC2
      fun_prop
    · change Differentiable ℂ sixth11OneC3
      unfold sixth11OneC3
      fun_prop
  · unfold sixth11OneP; fun_prop
  · intro t ht j
    fin_cases j
    · exact sixth11One_bound_0 t ht
    · exact sixth11One_bound_1 t ht
    · exact sixth11One_bound_2 t ht
    · exact sixth11One_bound_3 t ht
  · norm_num [sixth11OneNewtonBounds,Fin.sum_univ_succ]
  · norm_num [sixth11OneNewtonBounds,Fin.sum_univ_succ]
  · intro j x
    fin_cases j <;> simp [sixth11OneNewtonCoefficients,sixth11OneC0,sixth11OneC1,sixth11OneC2,sixth11OneC3,← Complex.ofReal_pow]
  · intro x
    simp [sixth11OneP,← Complex.ofReal_pow]
  · exact sixth11One_Q_nonzero
  · exact sixth11One_shift_identity

end DerivativeChainContinuation


