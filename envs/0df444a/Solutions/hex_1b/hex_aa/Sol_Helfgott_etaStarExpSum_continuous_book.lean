-- Prove2me | solution 1 for Helfgott.etaStarExpSum_continuous_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T02:18:15.10572+00:00
-- url     : https://prove2.me/submissions/7aba9bb8-7e9a-464c-b159-1c724298d575

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Theorems.hex_19.hex_d1.Thm_Helfgott_summable_etaStar_book
open MeasureTheory Real
open scoped BigOperators Classical

/-- `S_{η_*}(α, x) = ∑ₙ Λ(n) η_*(n/x) e(nα)` is continuous on the circle. -/
theorem solution {x : ℝ} (hx : 0 < x) :
    Continuous (fun α : AddCircle (1 : ℝ) => Helfgott.coordinatedExpSum Helfgott.etaStar x α) := by
  unfold Helfgott.coordinatedExpSum Helfgott.expSum
  -- each summand `(Λ n · η_*(n/x)) · fourier n` is continuous, and the series converges
  -- absolutely (by `summable_etaStar_book`), so the whole tsum is continuous.
  apply continuous_tsum (fun n : ℕ => ?_) (u := fun n => ‖((ArithmeticFunction.vonMangoldt n * Helfgott.etaStar ((n : ℝ) / x) : ℝ) : ℂ)‖) (Helfgott.summable_etaStar_book x hx) (fun n α => ?_)
  · -- `α ↦ c n · fourier n α` is continuous (constant times a continuous map)
    apply Continuous.const_mul
    exact (fourier (n : ℤ) : C(AddCircle (1 : ℝ), ℂ)).continuous
  · -- `‖c n · fourier n α‖ ≤ ‖c n‖` because `‖fourier n α‖ = 1`
    have h1 : ‖((ArithmeticFunction.vonMangoldt n * Helfgott.etaStar ((n : ℝ) / x) : ℝ) : ℂ) * (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) α‖ ≤
        ‖((ArithmeticFunction.vonMangoldt n * Helfgott.etaStar ((n : ℝ) / x) : ℝ) : ℂ)‖ * ‖(fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) α‖ :=
      norm_mul_le _ _
    have hnorm : ‖(fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) α‖ ≤ 1 := by
      rcases Quotient.exists_rep α with ⟨x, hx⟩
      rw [← hx, fourier_coe_apply]
      rw [Complex.norm_exp]
      simp
    calc ‖((ArithmeticFunction.vonMangoldt n * Helfgott.etaStar ((n : ℝ) / x) : ℝ) : ℂ) * (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) α‖
        ≤ ‖((ArithmeticFunction.vonMangoldt n * Helfgott.etaStar ((n : ℝ) / x) : ℝ) : ℂ)‖ * ‖(fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) α‖ := h1
      _ ≤ ‖((ArithmeticFunction.vonMangoldt n * Helfgott.etaStar ((n : ℝ) / x) : ℝ) : ℂ)‖ * 1 := by
        exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = ‖((ArithmeticFunction.vonMangoldt n * Helfgott.etaStar ((n : ℝ) / x) : ℝ) : ℂ)‖ := by ring
