-- Prove2me | solution 1 for Young.Hybrid.smoothSumInf_diag_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:56:47.051225+00:00
-- url     : https://prove2.me/submissions/8dc1d9d2-1f35-49e8-8c8c-45702690035c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_f4.hex_79.Thm_Young_Hybrid_integral_w_abs_div_le
import Theorems.hex_a8.hex_fe.Thm_Young_Hybrid_norm_wHat_le
import Theorems.hex_a0.hex_78.Thm_Young_Hybrid_sum_moduliW_le
import Mathlib

/-!
# `S_∞`: orthogonality, the diagonal and the divisor switch (blueprint, Prop. 5.5, Steps 1–4)

`S_∞` is Young's smooth sum over *all* characters `ψ mod qk`. This file carries out the finite,
exact steps of the blueprint's treatment of `S_∞`.

* `wHat w T L = ∫ w(|t|/T) e^{itL} dt` (the paper's `T ŵ(TL)`), with `wHat_neg` (it is
  conjugated by `L ↦ −L`) and `norm_wHat_le` (it is at most `wHat w T 0 = ∫ w(|t|/T) dt`).
* **Step 1** (`smoothSumInf_eq`): by orthogonality,
  `S_∞ = ∑_q w(q/Q) qk ∑_{x, y} 1[(a₂b₁, qk) = 1, a₁b₂ ≡ a₂b₁ (qk)] α_x \bar α_y W(log a₁b₂ − log a₂b₁)`.
  The weight `qk/φ(qk)` cancels `φ(qk)` exactly.
* **Step 3, the diagonal (5.26)** (`smoothSumInf_diag_le`): the terms with `a₁b₂ = a₂b₁` are the
  terms `x = y`, and they contribute at most `(∑_q w(q/Q) qk) W(0) ‖α‖²`, which is `≪ Q²kT ‖α‖²`.
* **Step 4, sign symmetry** (`offDiag_eq_two_re`): the off-diagonal part is `2 Re O₊`, where `O₊`
  keeps the terms with `a₁b₂ > a₂b₁`.
* **The congruence simplifies** (`coprime_dvd_sub_iff`): with `u = g m₁`, `v = g m₂` and
  `(m₁, m₂) = 1`, the condition `(v, n) = 1 ∧ n ∣ u − v` is `(g, n) = 1 ∧ n ∣ m₁ − m₂`.
* **Möbius and the divisor switch** (`sum_moduli_eq_sum_r`): for `D = m₁ − m₂ > 0`, the sum over
  moduli `q` with `(q, g) = 1` and `qk ∣ D` becomes `∑_{d ∣ g} μ(d) ∑_{r : dkr ∣ D}` evaluated at
  `q = D/(kr)`.
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

/-! ### The Fourier weight `W(L) = ∫ w(|t|/T) e^{itL} dt` -/



















theorem integral_w_abs_div_nonneg (w : YWeight) (T : ℝ) : 0 ≤ ∫ t : ℝ, w.w (|t| / T) :=
  integral_nonneg fun _ ↦ w.nonneg _

/-! ### Step 1: orthogonality -/











/-! ### Steps 3–4: the diagonal and sign symmetry -/











open scoped Classical in
theorem sInfTerm_self (w : YWeight) (T : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) (x : ℕ × ℕ) :
    ‖sInfTerm w T m α x x‖ ≤ (∫ t : ℝ, w.w (|t| / T)) * ‖α x‖ ^ 2 := by
  unfold sInfTerm
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm, ← pow_two]
    exact mul_le_mul_of_nonneg_right (norm_wHat_le w T _) (sq_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (integral_w_abs_div_nonneg w T) (sq_nonneg _)







/-! ### The congruence condition, Möbius detection and the divisor switch -/







/-! ### Assembling the moduli sum for one off-diagonal pair -/











end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The diagonal (5.26)**: `|∑_q w(q/Q) qk ∑_x (x, x)| ≤ 16 B² Q²kT ‖α‖²` when `w ≤ B`. -/
theorem solution (w : YWeight) {Q T N B : ℝ} {k : ℕ} (hQ : 0 ≤ Q) (hT : 0 < T)
    (hB : ∀ x, w.w x ≤ B) (α : ℕ × ℕ → ℂ) :
    ‖∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x‖ ≤
      16 * B ^ 2 * Q ^ 2 * k * T * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  set I := ∫ t : ℝ, w.w (|t| / T)
  have hI0 : 0 ≤ I := integral_w_abs_div_nonneg w T
  have hA : 0 ≤ ∑ x ∈ pairs N, ‖α x‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  calc _ ≤ ∑ q ∈ moduliW Q, ‖(w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ moduliW Q, w.w (q / Q) * ((q * k : ℕ) : ℝ) * (I * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
        refine sum_le_sum fun q _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.nonneg _),
          Complex.norm_natCast, mul_sum]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (sum_le_sum fun x _ ↦ sInfTerm_self w T _ α x)) (mul_nonneg (w.nonneg _) (Nat.cast_nonneg _))
    _ = (∑ q ∈ moduliW Q, w.w (q / Q) * ((q * k : ℕ) : ℝ)) * (I * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
        rw [sum_mul]
    _ ≤ (4 * B * Q ^ 2 * k) * ((4 * B * T) * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
        have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
        exact mul_le_mul (sum_moduliW_le w hQ hB)
          (mul_le_mul_of_nonneg_right (integral_w_abs_div_le w hT hB) hA) (by positivity)
          (by positivity)
    _ = _ := by ring
