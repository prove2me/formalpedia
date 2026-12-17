-- Prove2me | solution 1 for Young.Hybrid.norm_LFunctionTrivChar_two_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:39:04.412936+00:00
-- url     : https://prove2.me/submissions/b94ce3cb-2bbf-44af-99d7-b650bb146941

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_38.hex_6e.Thm_Young_Hybrid_norm_copInd_le
import Theorems.hex_07.hex_fc.Thm_Young_Hybrid_tsum_copInd
import Mathlib

/-!
# The dual expansion of the pair kernel (Theorem 1.5, stage E)

For `χ` induced by a primitive even `χ* ≠ 1` mod `q`, shifting the pair kernel to `Re s = -ε`,
applying the functional equation and factoring the gcd gives
`K_χ(u) = Σ_{(a,b)=1} χ(a) \bar χ(b) (a/b)^{iu} (1/2π) ∫ w̃(s) D(s) (ab)^{s-1} dt`, `s = -ε + it`,
where `D(s) = N^s R(s,u) q^{1-2s} γ_{1-s}(u) L(2 - 2s, χ₀)` (`dual_expand`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-! ### The Euler factor ratio -/











/-! ### `L(2 - 2s, χ₀)` and `γ_{1-s}` -/



theorem summable_inv_sq_succ : Summable fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv (p := 2).2 (by norm_num))
  exact h.congr fun n ↦ by push_cast; ring

theorem norm_copInd_term_le (M n : ℕ) {w : ℂ} (hw : 1 ≤ w.re) :
    ‖copInd M n * ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w)‖ ≤ ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
  have h1 : (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  calc ‖copInd M n‖ * ((((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-w.re)
      ≤ 1 * ((((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-1 : ℝ) :=
        mul_le_mul (norm_copInd_le M n) (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
          (by positivity) (by norm_num)
    _ = _ := by rw [Real.rpow_neg_one, one_mul]









/-! ### The dual factor -/







/-! ### The dual expansion -/







end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution (M : ℕ) [NeZero M] {w : ℂ} (hw : 1 ≤ w.re) :
    ‖DirichletCharacter.LFunctionTrivChar M (2 * w)‖ ≤ zeta2 := by
  rw [← tsum_copInd M (by linarith)]
  have hs : Summable fun n : ℕ ↦ ‖copInd M n * ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w)‖ :=
    summable_inv_sq_succ.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ norm_copInd_term_le M n hw
  exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum (fun n ↦ norm_copInd_term_le M n hw)
    hs summable_inv_sq_succ)
