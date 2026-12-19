-- Prove2me | Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
-- name    : DerivativeChainContinuation_ValidatedPolynomialBranch
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:57:05.684788+00:00
-- url     : https://prove2.me/theorems/3f60f1cb-d9ff-4f7b-b9cb-94d8df27744e
-- title:
--   Fixed-point construction of an analytic polynomial inverse branch
-- statement:
--   A finite polynomial contraction supplies an inverse branch near the specified approximation. The coefficient, mapping, contraction, reality and nonvanishing hypotheses remain explicit. This is a supporting construction for the branch definitions.
--
--   Formalization Note. The exact statement types used inside the definition bundle are:
--
--   ```lean
--   DerivativeChainContinuation.validated_polynomial_branch : ∀ (d : ℕ) (c : Fin (d + 1) → ℂ → ℂ) (B : Fin (d + 1) → ℝ) (P Q : ℂ → ℂ) (G : ℂ → ℂ → ℂ) (R M : ℝ),
--     0 < R →
--       0 ≤ M →
--         (∀ (j : Fin (d + 1)), 0 ≤ B j) →
--           (∀ (j : Fin (d + 1)), Differentiable ℂ (c j)) →
--             Differentiable ℂ P →
--               (∀ (t : ℂ), ‖t‖ ≤ R → ∀ (j : Fin (d + 1)), ‖c j t‖ ≤ B j) →
--                 ∑ j, B j * M ^ ↑j ≤ M →
--                   ∑ j, B j * ↑↑j * M ^ (↑j - 1) ≤ 1 / 2 →
--                     (∀ (j : Fin (d + 1)) (x : ℝ), (c j ↑x).im = 0) →
--                       (∀ (x : ℝ), (P ↑x).im = 0) →
--                         (∀ (t : ℂ), ‖t‖ ≤ R → Q t ≠ 0) →
--                           (∀ (t y : ℂ),
--                               Q t * G t (P t + y) = y - DerivativeChainContinuation.polynomialContractionMap d c t y) →
--                             ∃ W,
--                               (∀ (t : ℂ), ‖t‖ ≤ R → ‖W t - P t‖ ≤ M ∧ G t (W t) = 0) ∧
--                                 DifferentiableOn ℂ W (Metric.ball 0 R) ∧ ∀ (x : ℝ), |x| ≤ R → (W ↑x).im = 0
--   ```
-- source:
--   https://github.com/Amal-David/derivative-chain-prize/blob/21d2a2ac5cd4b4e6263cbc715dd5f925427fc976/continuation_formal/Source/ValidatedPolynomialBranch.lean#L5-L28

import Mathlib
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
namespace DerivativeChainContinuation

theorem validated_polynomial_branch (d : ℕ) (c : Fin (d+1) → ℂ → ℂ)
    (B : Fin (d+1) → ℝ) (P Q : ℂ → ℂ) (G : ℂ → ℂ → ℂ) (R M : ℝ)
    (hR : 0 < R) (hM : 0 ≤ M) (hB : ∀ j,0 ≤ B j)
    (hc : ∀ j,Differentiable ℂ (c j)) (hP : Differentiable ℂ P)
    (hbound : ∀ t : ℂ,‖t‖ ≤ R → ∀ j,‖c j t‖ ≤ B j)
    (hmap : (∑ j,B j*M^j.val) ≤ M)
    (hcontract : (∑ j,B j*(j.val:ℝ)*M^(j.val-1)) ≤ 1/2)
    (hreal : ∀ j,∀ x : ℝ,(c j (x:ℂ)).im=0)
    (hPreal : ∀ x : ℝ,(P (x:ℂ)).im=0)
    (hQ : ∀ t : ℂ,‖t‖ ≤ R → Q t ≠ 0)
    (hidentity : ∀ t y : ℂ,Q t*G t (P t+y)=y-polynomialContractionMap d c t y) :
    ∃ W : ℂ → ℂ,
      (∀ t : ℂ,‖t‖ ≤ R → ‖W t-P t‖ ≤ M ∧ G t (W t)=0) ∧
      DifferentiableOn ℂ W (Metric.ball 0 R) ∧
      ∀ x : ℝ,|x| ≤ R → (W (x:ℂ)).im=0 := by
  obtain ⟨Y,hY,hhol,hYr⟩ := finite_polynomial_contraction d c B R M hR hM hB hc hbound hmap hcontract hreal
  refine ⟨(fun t => P t+Y t),?_,hP.differentiableOn.add hhol,?_⟩
  · intro t ht
    refine ⟨by simpa only [add_sub_cancel_left] using (hY t ht).1,?_⟩
    have hh := hidentity t (Y t)
    rw [(hY t ht).2,sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hQ t ht)
  · intro x hx
    simp only [Complex.add_im,hPreal,hYr x hx,add_zero]
end DerivativeChainContinuation


