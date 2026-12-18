-- Prove2me | Definitions.hex_92.hex_57.Def_YuQ9_Fourier_BodyAux
-- name    : YuQ9_Fourier_BodyAux
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:30:50.208194+00:00
-- url     : https://prove2.me/theorems/9257601c-23a0-5cc9-bd04-1275365bcac8
-- title:
--   YuQ9.Fourier.BodyAux: verbatim lift of upstream YuQ9/Fourier/BodyAux.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Fourier/BodyAux.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 78 public constants, 6 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 563-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_de.hex_39.Def_QStab_Fourier_HCAux
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_44.hex_8a.Def_YuQ9_Cert_Ball96ExtCoreSound
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Fourier.BodyAux`: Analytic Body Inequalities, Product Telescoping, and `FourierSection`

Provides:
1. Purely algebraic / calculus proofs (zero floating point, zero panels) of the sharp
   body inequalities on `|x| ≤ π/2`:
   - `log_cos_le_neg_sq_div_two_sub_pow_four`: `log(cos x) ≤ -x²/2 - x⁴/12` on `[0, π/2)`.
   - `cos_le_exp_neg_sq_div_two`: `0 ≤ cos x ≤ exp(-x²/2)` on `|x| ≤ π/2`.
   - `body_poly_bound` (Theorem 4.1):
     `1 - exp(x²/2) cos x ≤ x⁴/12 + x⁶/45 + (43/10000) x⁸` on `|x| ≤ π/2`.
   - `body_exp_bound` (Theorem 4.3):
     `0 ≤ exp(-x²/2) - cos x ≤ (1/12) x⁴ exp(-x²/5)` on `|x| ≤ π/2`.
2. Finite-product telescoping bounds (`prod_sub_prod_le_sum`, `one_sub_prod_le_sum`).
3. Self-contained reflected section decomposition `FourierSection ι` (with constructor
   from any balanced monotone Boolean function on `Option ι → Bool`), balanced
   odd-symmetrizations `Ftilde_pos` / `Ftilde_neg`, fourth-moment sum identity
   `S₄(F̃₊) + S₄(F̃₋) = 2 β⁴ + 2 S₄(c) + 12 ∑ aⱼ² d̂(j)² + 2 ∑ d̂(j)⁴`, minority fiber
   indicators `h_pos` / `h_neg`, and `E[Y⁴] = 3 v² - 2 S₄(c)`.
-/

namespace YuQ9.Fourier

open Finset QStab QStab.HC

/-! ## 1. Alternating Taylor Bounds for `exp(-u)` and `cos x` -/

private lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ}
    (h0 : 0 ≤ f 0) (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hnn : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hcont : ContinuousOn f (Set.Icc 0 x) :=
    fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) := by
    rw [interior_Icc]
    exact fun t ht => (hd t ht.1.le).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff fun t ht => by
    rw [interior_Icc] at ht
    rw [(hd t ht.1.le).deriv]
    exact hnn t ht.1.le
  exact h0.trans (hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx)

/-- Alternating partial sums of `exp(-u)`: `T_n(u) = ∑_{k=0}^{n-1} (-u)^k / k!`. -/
noncomputable def expNegTaylor (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-u) ^ k / (k.factorial : ℝ)

private lemma hasDerivAt_expNegTaylor (n : ℕ) (u : ℝ) :
    HasDerivAt (expNegTaylor (n + 1)) (-expNegTaylor n u) u := by
  induction n with
  | zero =>
    have hfn : expNegTaylor 1 = fun _ : ℝ => (1 : ℝ) := funext fun x => by simp [expNegTaylor]
    rw [hfn]; simp only [expNegTaylor, Finset.range_zero, Finset.sum_empty, neg_zero]
    exact hasDerivAt_const u 1
  | succ k ih =>
    have hfn : expNegTaylor (k + 2) =
        fun x => expNegTaylor (k + 1) x + (-x) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      funext fun x => Finset.sum_range_succ _ (k + 1)
    have hrhs : -expNegTaylor (k + 1) u =
        -expNegTaylor k u + -((-u) ^ k / (k.factorial : ℝ)) := by
      unfold expNegTaylor; rw [Finset.sum_range_succ]; ring
    rw [hfn, hrhs]
    refine ih.add ?_
    have h1 : HasDerivAt (fun x : ℝ => (-x) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (-u) ^ k * (-1)) u :=
      ((hasDerivAt_id u).neg).pow (k + 1)
    refine (h1.div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hne]

/-- Alternating Taylor inequalities for `exp(-u)` on `u ≥ 0`:
`(-1)^n (exp(-u) - expNegTaylor n u) ≥ 0`. -/
theorem expNeg_alternating_taylor (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1 : ℝ) ^ n * (Real.exp (-u) - expNegTaylor n u) := by
  induction n generalizing u with
  | zero =>
    simp [expNegTaylor, (Real.exp_pos _).le]
  | succ k ih =>
    let f : ℝ → ℝ := fun x => (-1 : ℝ) ^ (k + 1) * (Real.exp (-x) - expNegTaylor (k + 1) x)
    have h0 : 0 ≤ f 0 := by
      dsimp [f]; rw [neg_zero, Real.exp_zero]
      have hT : expNegTaylor (k + 1) 0 = 1 := by
        unfold expNegTaylor; rw [Finset.sum_range_succ']; simp [zero_pow]
      rw [hT, sub_self, mul_zero]
    have hd : ∀ x ≥ 0, HasDerivAt f ((-1 : ℝ) ^ k * (Real.exp (-x) - expNegTaylor k x)) x := by
      intro x _
      have he : HasDerivAt (fun z => Real.exp (-z)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
      refine ((he.sub (hasDerivAt_expNegTaylor k x)).const_mul ((-1 : ℝ) ^ (k + 1))).congr_deriv ?_
      rw [pow_succ]; ring
    exact nonneg_of_hasDerivAt_nonneg_Ici h0 hd (fun x hx => ih hx) u hu

lemma exp_neg_ge_taylor5 {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 ≤ Real.exp (-u) := by
  have h := expNeg_alternating_taylor 6 hu
  unfold expNegTaylor at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp_neg_le_taylor6 {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 + u ^ 6 / 720 := by
  have h := expNeg_alternating_taylor 7 hu
  unfold expNegTaylor at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

/-- Alternating Taylor partial sums of `cos x` (degree `2n - 2`) and `sin x` (degree `2n - 1`). -/
noncomputable def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

noncomputable def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

private lemma hasDerivAt_cosTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (n + 1)) (-sinTaylor n x) x := by
  have hfn : cosTaylor (n + 1) = fun t =>
      1 + ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ (k + 1) * t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) := by
    funext t; unfold cosTaylor; rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [show 2 * (k + 1) = 2 * k + 2 by omega]; ring_nf
  rw [hfn]
  have hsum : HasDerivAt (fun t => ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ (k + 1) * t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ))
      (∑ k ∈ Finset.range n,
        -((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) x := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hp : HasDerivAt (fun t : ℝ => t ^ (2 * k + 2))
        (((2 * k + 2 : ℕ) : ℝ) * x ^ (2 * k + 1)) x := by
      simpa using hasDerivAt_pow (2 * k + 2) x
    refine ((hp.const_mul ((-1 : ℝ) ^ (k + 1))).div_const ((2 * k + 2).factorial : ℝ)).congr_deriv ?_
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hne : ((2 * k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have htot := (hasDerivAt_const x (1 : ℝ)).add hsum
  refine htot.congr_deriv ?_
  unfold sinTaylor
  rw [zero_add, Finset.sum_neg_distrib]

private lemma hasDerivAt_sinTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor n) (cosTaylor n x) x := by
  unfold sinTaylor cosTaylor
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hp : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1))
      (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
    simpa using hasDerivAt_pow (2 * k + 1) x
  refine ((hp.const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1).factorial : ℝ)).congr_deriv ?_
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- Simultaneous alternating Taylor inequalities for `cos x` and `sin x` on `x ≥ 0` (`n ≥ 1`):
`(-1)^n (cos x - cosTaylor n x) ≥ 0` and `(-1)^n (sin x - sinTaylor n x) ≥ 0`. -/
theorem cos_sin_alternating_taylor (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ) ^ (n + 1) * (Real.cos x - cosTaylor (n + 1) x) ∧
    0 ≤ (-1 : ℝ) ^ (n + 1) * (Real.sin x - sinTaylor (n + 1) x) := by
  induction n generalizing x with
  | zero =>
    have hcos : ∀ t : ℝ, 0 ≤ (-1 : ℝ) ^ 1 * (Real.cos t - cosTaylor 1 t) := fun t => by
      simp only [pow_one, cosTaylor, Finset.sum_range_one, pow_zero, mul_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      linarith [Real.cos_le_one t]
    refine ⟨hcos x, ?_⟩
    have hd : ∀ t ≥ 0, HasDerivAt (fun y => (-1 : ℝ) ^ 1 * (Real.sin y - sinTaylor 1 y))
        ((-1 : ℝ) ^ 1 * (Real.cos t - cosTaylor 1 t)) t := fun t _ => by
      have h1 := (Real.hasDerivAt_sin t).sub (hasDerivAt_sinTaylor 1 t)
      exact h1.const_mul ((-1 : ℝ) ^ 1)
    have h0 : 0 ≤ (-1 : ℝ) ^ 1 * (Real.sin 0 - sinTaylor 1 0) := by simp [sinTaylor]
    exact nonneg_of_hasDerivAt_nonneg_Ici h0 hd (fun t _ => hcos t) x hx
  | succ k ih =>
    have hcos : ∀ t ≥ 0, 0 ≤ (-1 : ℝ) ^ (k + 2) * (Real.cos t - cosTaylor (k + 2) t) := by
      intro t ht
      have h0 : 0 ≤ (-1 : ℝ) ^ (k + 2) * (Real.cos 0 - cosTaylor (k + 2) 0) := by
        have hct : cosTaylor (k + 2) 0 = 1 := by
          unfold cosTaylor; rw [Finset.sum_range_succ']; simp [zero_pow]
        rw [Real.cos_zero, hct, sub_self, mul_zero]
      have hd : ∀ y ≥ 0, HasDerivAt (fun z => (-1 : ℝ) ^ (k + 2) * (Real.cos z - cosTaylor (k + 2) z))
          ((-1 : ℝ) ^ (k + 1) * (Real.sin y - sinTaylor (k + 1) y)) y := fun y _ => by
        have h1 := (Real.hasDerivAt_cos y).sub (hasDerivAt_cosTaylor (k + 1) y)
        refine (h1.const_mul ((-1 : ℝ) ^ (k + 2))).congr_deriv ?_
        rw [pow_succ]; ring
      exact nonneg_of_hasDerivAt_nonneg_Ici h0 hd (fun y hy => (ih hy).2) t ht
    refine ⟨hcos x hx, ?_⟩
    have h0 : 0 ≤ (-1 : ℝ) ^ (k + 2) * (Real.sin 0 - sinTaylor (k + 2) 0) := by
      have hst : sinTaylor (k + 2) 0 = 0 := by
        unfold sinTaylor
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [zero_pow (by omega : 2 * j + 1 ≠ 0)]
      rw [Real.sin_zero, hst, sub_self, mul_zero]
    have hd : ∀ y ≥ 0, HasDerivAt (fun z => (-1 : ℝ) ^ (k + 2) * (Real.sin z - sinTaylor (k + 2) z))
        ((-1 : ℝ) ^ (k + 2) * (Real.cos y - cosTaylor (k + 2) y)) y := fun y _ =>
      ((Real.hasDerivAt_sin y).sub (hasDerivAt_sinTaylor (k + 2) y)).const_mul _
    exact nonneg_of_hasDerivAt_nonneg_Ici h0 hd hcos x hx

lemma cos_ge_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := (cos_sin_alternating_taylor 5 hx).1
  unfold cosTaylor at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

/-! ## 2. Sharp Cosine & Body Inequalities on `|x| ≤ π / 2` -/

/-- On `[0, π/2)`, `tan x ≥ x + x³ / 3`. -/
theorem tan_ge_self_add_cube_div_three {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < Real.pi / 2) :
    x + x ^ 3 / 3 ≤ Real.tan x := by
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hx1⟩
  have htan_ge : ∀ t ∈ Set.Icc (0 : ℝ) x, t ≤ Real.tan t := by
    let g : ℝ → ℝ := fun t => Real.tan t - t
    have hgd : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (Real.tan t ^ 2) t := by
      intro t ht
      have hc : Real.cos t ≠ 0 := (hcos_pos t ht).ne'
      have h1 := (Real.hasDerivAt_tan hc).sub (hasDerivAt_id t)
      refine h1.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have hsc := Real.sin_sq_add_cos_sq t
      field_simp [hc]; linarith
    have hcont : ContinuousOn g (Set.Icc 0 x) :=
      fun t ht => (hgd t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 x)) := by
      rw [interior_Icc]
      exact fun t ht => (hgd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff fun t ht => by
      rw [interior_Icc] at ht
      rw [(hgd t ⟨ht.1.le, ht.2.le⟩).deriv]; positivity
    intro t ht
    have := hmono ⟨le_rfl, hx0⟩ ht ht.1
    dsimp [g] at this; rw [Real.tan_zero] at this; linarith
  let h : ℝ → ℝ := fun t => Real.tan t - t - t ^ 3 / 3
  have hhd : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt h (Real.tan t ^ 2 - t ^ 2) t := by
    intro t ht
    have hc : Real.cos t ≠ 0 := (hcos_pos t ht).ne'
    have h1 := ((Real.hasDerivAt_tan hc).sub (hasDerivAt_id t)).sub ((hasDerivAt_pow 3 t).div_const 3)
    refine h1.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hsc := Real.sin_sq_add_cos_sq t
    norm_num
    field_simp [hc]; linarith
  have hcont : ContinuousOn h (Set.Icc 0 x) :=
    fun t ht => (hhd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc 0 x)) := by
    rw [interior_Icc]
    exact fun t ht => (hhd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff fun t ht => by
    rw [interior_Icc] at ht
    rw [(hhd t ⟨ht.1.le, ht.2.le⟩).deriv]
    have hle := htan_ge t ⟨ht.1.le, ht.2.le⟩
    nlinarith [ht.1]
  have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  dsimp [h] at this; rw [Real.tan_zero] at this; linarith

/-- On `[0, π/2)`, `log(cos x) ≤ -x²/2 - x⁴/12`. -/
theorem log_cos_le_neg_sq_div_two_sub_pow_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < Real.pi / 2) :
    Real.log (Real.cos x) ≤ -(x ^ 2) / 2 - x ^ 4 / 12 := by
  let g : ℝ → ℝ := fun t => -(t ^ 2) / 2 - t ^ 4 / 12 - Real.log (Real.cos t)
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hx1⟩
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (Real.tan t - t - t ^ 3 / 3) t := by
    intro t ht
    have hc : Real.cos t ≠ 0 := (hcos_pos t ht).ne'
    have h1 : HasDerivAt (fun y => -(y ^ 2) / 2 - y ^ 4 / 12) (-t - t ^ 3 / 3) t := by
      have ha := (hasDerivAt_pow 2 t).neg.div_const 2
      have hb := (hasDerivAt_pow 4 t).div_const 12
      exact (ha.sub hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => Real.log (Real.cos y)) (-Real.tan t) t := by
      have hlog := (Real.hasDerivAt_cos t).log hc
      refine hlog.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos]; ring
    exact (h1.sub h2).congr_deriv (by ring)
  have hcont : ContinuousOn g (Set.Icc 0 x) :=
    fun t ht => (hgd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 x)) := by
    rw [interior_Icc]
    exact fun t ht => (hgd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff fun t ht => by
    rw [interior_Icc] at ht
    rw [(hgd t ⟨ht.1.le, ht.2.le⟩).deriv]
    linarith [tan_ge_self_add_cube_div_three ht.1.le (ht.2.trans_le hx1.le)]
  have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  dsimp [g] at this; rw [Real.cos_zero, Real.log_one] at this; linarith

/-- On `|x| ≤ π/2`, `0 ≤ cos x ≤ exp(-x²/2)`. -/
theorem cos_le_exp_neg_sq_div_two {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    0 ≤ Real.cos x ∧ Real.cos x ≤ Real.exp (-(x ^ 2) / 2) := by
  have hx' := abs_le.mp hx
  refine ⟨Real.cos_nonneg_of_mem_Icc hx', ?_⟩
  wlog hnn : 0 ≤ x generalizing x
  · have h := this (x := -x) (by simpa [abs_neg] using hx) (by constructor <;> linarith) (by linarith)
    simpa [Real.cos_neg, neg_sq] using h
  rcases eq_or_lt_of_le (abs_of_nonneg hnn ▸ hx) with rfl | hlt
  · rw [Real.cos_pi_div_two]; exact (Real.exp_pos _).le
  · have hpos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hlog := log_cos_le_neg_sq_div_two_sub_pow_four hnn hlt
    have hle : Real.log (Real.cos x) ≤ -(x ^ 2) / 2 := by nlinarith [sq_nonneg (x ^ 2)]
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hle

private lemma pi_lt_315 : Real.pi < 3.15 := by
  have hlt : YuHalf.Cert.B.lt YuHalf.Cert.B.piBall (YuHalf.Cert.B.ofRat 63 20) = true := by
    decide +kernel
  have hpi := YuHalf.Cert.B.lt_sound hlt YuHalf.Cert.Bmem_piBall (YuHalf.Cert.Bmem_ofRat 63 20)
  norm_num at hpi
  linarith

private lemma sq_le_five_halves_of_abs_le_pi_div_two {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    x ^ 2 ≤ 5 / 2 := by
  have hpi : Real.pi < 3.15 := pi_lt_315
  have habs : |x| ≤ 3.15 / 2 := hx.trans (by linarith)
  rw [← sq_abs]
  nlinarith [abs_nonneg x]

/-- **Theorem 4.1 Body Polynomial Bound:** for all `|x| ≤ π/2`,
`1 - exp(x²/2) cos x ≤ x⁴/12 + x⁶/45 + (43/10000) x⁸`.
Proved purely algebraically via alternating Taylor bounds + strictly positive degree-6
Bernstein polynomial on `y = x² ∈ [0, 5/2]`. -/
theorem body_poly_bound {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    1 - Real.exp (x ^ 2 / 2) * Real.cos x ≤
      x ^ 4 / 12 + x ^ 6 / 45 + (43 / 10000 : ℝ) * x ^ 8 := by
  wlog hnn : 0 ≤ x generalizing x
  · have h := this (x := -x) (by simpa [abs_neg] using hx) (by linarith)
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    have h8 : (-x) ^ 8 = x ^ 8 := by ring
    simpa [Real.cos_neg, h2, h4, h6, h8] using h
  set y : ℝ := x ^ 2
  have hy0 : 0 ≤ y := sq_nonneg x
  have hy52 : y ≤ 5 / 2 := sq_le_five_halves_of_abs_le_pi_div_two hx
  set P : ℝ := 1 - y ^ 2 / 12 - y ^ 3 / 45 - (43 / 10000 : ℝ) * y ^ 4
  have hgoal_iff : Real.exp (-(y / 2)) * P ≤ Real.cos x →
      1 - Real.exp (x ^ 2 / 2) * Real.cos x ≤ x ^ 4 / 12 + x ^ 6 / 45 + (43 / 10000 : ℝ) * x ^ 8 := by
    intro h
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (y / 2)).le
    rw [← mul_assoc, ← Real.exp_add, show y / 2 + -(y / 2) = 0 by ring, Real.exp_zero, one_mul] at hmul
    have hP : P = 1 - (x ^ 4 / 12 + x ^ 6 / 45 + (43 / 10000 : ℝ) * x ^ 8) := by
      simp only [P, y]; ring
    rw [hP] at hmul; linarith
  apply hgoal_iff
  rcases le_or_gt P 0 with hP | hP
  · calc Real.exp (-(y / 2)) * P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hP
      _ ≤ Real.cos x := (cos_le_exp_neg_sq_div_two hx).1
  · have he : Real.exp (-(y / 2)) ≤
        1 - (y / 2) + (y / 2) ^ 2 / 2 - (y / 2) ^ 3 / 6 + (y / 2) ^ 4 / 24 -
          (y / 2) ^ 5 / 120 + (y / 2) ^ 6 / 720 :=
      exp_neg_le_taylor6 (by positivity)
    have hc : 1 - y / 2 + y ^ 2 / 24 - y ^ 3 / 720 + y ^ 4 / 40320 - y ^ 5 / 3628800 ≤ Real.cos x := by
      have := cos_ge_taylor5 hnn
      have hy2 : x ^ 2 = y := rfl
      have hy4 : x ^ 4 = y ^ 2 := by simp [y]; ring
      have hy6 : x ^ 6 = y ^ 3 := by simp [y]; ring
      have hy8 : x ^ 8 = y ^ 4 := by simp [y]; ring
      have hy10 : x ^ 10 = y ^ 5 := by simp [y]; ring
      linarith
    have hstep1 : Real.exp (-(y / 2)) * P ≤
        (1 - (y / 2) + (y / 2) ^ 2 / 2 - (y / 2) ^ 3 / 6 + (y / 2) ^ 4 / 24 -
          (y / 2) ^ 5 / 120 + (y / 2) ^ 6 / 720) * P :=
      mul_le_mul_of_nonneg_right he hP.le
    set t : ℝ := (2 / 5 : ℝ) * y
    set u : ℝ := 1 - t
    have ht0 : 0 ≤ t := by positivity
    have hu0 : 0 ≤ u := by simp only [u, t]; linarith
    have hbern :
        (1 - y / 2 + y ^ 2 / 24 - y ^ 3 / 720 + y ^ 4 / 40320 - y ^ 5 / 3628800) -
        (1 - (y / 2) + (y / 2) ^ 2 / 2 - (y / 2) ^ 3 / 6 + (y / 2) ^ 4 / 24 -
          (y / 2) ^ 5 / 120 + (y / 2) ^ 6 / 720) * P =
        y ^ 4 * (
          (431 / 420000 : ℝ) * u ^ 6 +
          6 * (183103 / 272160000 : ℝ) * t * u ^ 5 +
          15 * (1880303 / 4354560000 : ℝ) * t ^ 2 * u ^ 4 +
          20 * (3036953 / 11612160000 : ℝ) * t ^ 3 * u ^ 3 +
          15 * (9687403 / 69672960000 : ℝ) * t ^ 4 * u ^ 2 +
          6 * (13884937 / 278691840000 : ℝ) * t ^ 5 * u +
          (389 / 1966080000 : ℝ) * t ^ 6) := by
      simp only [P, u, t]; ring
    have hbern_nn : 0 ≤ y ^ 4 * (
        (431 / 420000 : ℝ) * u ^ 6 +
        6 * (183103 / 272160000 : ℝ) * t * u ^ 5 +
        15 * (1880303 / 4354560000 : ℝ) * t ^ 2 * u ^ 4 +
        20 * (3036953 / 11612160000 : ℝ) * t ^ 3 * u ^ 3 +
        15 * (9687403 / 69672960000 : ℝ) * t ^ 4 * u ^ 2 +
        6 * (13884937 / 278691840000 : ℝ) * t ^ 5 * u +
        (389 / 1966080000 : ℝ) * t ^ 6) := by positivity
    linarith

/-- **Theorem 4.3 Exponential Body Lemma:** for all `|x| ≤ π/2`,
`0 ≤ exp(-x²/2) - cos x ≤ (1/12) x⁴ exp(-x²/5)`.
Proved purely algebraically via alternating Taylor bounds + strictly positive degree-4
Bernstein polynomial on `y = x² ∈ [0, 5/2]`. -/
theorem body_exp_bound {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    0 ≤ Real.exp (-(x ^ 2) / 2) - Real.cos x ∧
    Real.exp (-(x ^ 2) / 2) - Real.cos x ≤ (1 / 12 : ℝ) * x ^ 4 * Real.exp (-(x ^ 2) / 5) := by
  refine ⟨by linarith [(cos_le_exp_neg_sq_div_two hx).2], ?_⟩
  wlog hnn : 0 ≤ x generalizing x
  · have h := this (x := -x) (by simpa [abs_neg] using hx) (by linarith)
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    have h8 : (-x) ^ 8 = x ^ 8 := by ring
    simpa [Real.cos_neg, h2, h4, h6, h8] using h
  set y : ℝ := x ^ 2
  have hy0 : 0 ≤ y := sq_nonneg x
  have hy52 : y ≤ 5 / 2 := sq_le_five_halves_of_abs_le_pi_div_two hx
  have he1 : 1 - (y / 5) + (y / 5) ^ 2 / 2 - (y / 5) ^ 3 / 6 + (y / 5) ^ 4 / 24 -
      (y / 5) ^ 5 / 120 ≤ Real.exp (-(y / 5)) := exp_neg_ge_taylor5 (by positivity)
  have he2 : Real.exp (-(y / 2)) ≤
      1 - (y / 2) + (y / 2) ^ 2 / 2 - (y / 2) ^ 3 / 6 + (y / 2) ^ 4 / 24 -
        (y / 2) ^ 5 / 120 + (y / 2) ^ 6 / 720 := exp_neg_le_taylor6 (by positivity)
  have hc : 1 - y / 2 + y ^ 2 / 24 - y ^ 3 / 720 + y ^ 4 / 40320 - y ^ 5 / 3628800 ≤ Real.cos x := by
    have := cos_ge_taylor5 hnn
    have hy4 : x ^ 4 = y ^ 2 := by simp [y]; ring
    have hy6 : x ^ 6 = y ^ 3 := by simp [y]; ring
    have hy8 : x ^ 8 = y ^ 4 := by simp [y]; ring
    have hy10 : x ^ 10 = y ^ 5 := by simp [y]; ring
    linarith
  set t : ℝ := (2 / 5 : ℝ) * y
  set u : ℝ := 1 - t
  have ht0 : 0 ≤ t := by positivity
  have hu0 : 0 ≤ u := by simp only [u, t]; linarith
  have hbern :
      (1 / 12 : ℝ) * y ^ 2 * (1 - (y / 5) + (y / 5) ^ 2 / 2 - (y / 5) ^ 3 / 6 + (y / 5) ^ 4 / 24 -
        (y / 5) ^ 5 / 120) -
      (1 - (y / 2) + (y / 2) ^ 2 / 2 - (y / 2) ^ 3 / 6 + (y / 2) ^ 4 / 24 -
        (y / 2) ^ 5 / 120 + (y / 2) ^ 6 / 720) +
      (1 - y / 2 + y ^ 2 / 24 - y ^ 3 / 720 + y ^ 4 / 40320 - y ^ 5 / 3628800) =
      y ^ 3 * (
        (1 / 360 : ℝ) * u ^ 4 +
        4 * (89 / 40320 : ℝ) * t * u ^ 3 +
        6 * (1951 / 1088640 : ℝ) * t ^ 2 * u ^ 2 +
        4 * (136477 / 92897280 : ℝ) * t ^ 3 * u +
        (19351 / 16588800 : ℝ) * t ^ 4) := by
    simp only [u, t]; ring
  have hbern_nn : 0 ≤ y ^ 3 * (
      (1 / 360 : ℝ) * u ^ 4 +
      4 * (89 / 40320 : ℝ) * t * u ^ 3 +
      6 * (1951 / 1088640 : ℝ) * t ^ 2 * u ^ 2 +
      4 * (136477 / 92897280 : ℝ) * t ^ 3 * u +
      (19351 / 16588800 : ℝ) * t ^ 4) := by positivity
  have hmul : (1 / 12 : ℝ) * y ^ 2 *
      (1 - (y / 5) + (y / 5) ^ 2 / 2 - (y / 5) ^ 3 / 6 + (y / 5) ^ 4 / 24 - (y / 5) ^ 5 / 120) ≤
      (1 / 12 : ℝ) * y ^ 2 * Real.exp (-(y / 5)) :=
    mul_le_mul_of_nonneg_left he1 (by positivity)
  have hrew : (1 / 12 : ℝ) * x ^ 4 * Real.exp (-(x ^ 2) / 5) = (1 / 12 : ℝ) * y ^ 2 * Real.exp (-(y / 5)) := by
    simp only [y]; ring_nf
  have hrew2 : -(x ^ 2) / 2 = -(y / 2) := by simp only [y]; ring
  rw [hrew, hrew2]; linarith

/-- Direct corollary in multiplicative form: on `|x| ≤ π/2`,
`1 - exp(x²/2) cos x ≤ (1/12) x⁴ exp((3/10) x²) ≤ (1/5) x⁴ exp(x²/2)`. -/
theorem one_sub_exp_mul_cos_le_exp310 {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    1 - Real.exp (x ^ 2 / 2) * Real.cos x ≤ (1 / 12 : ℝ) * x ^ 4 * Real.exp ((3 / 10 : ℝ) * x ^ 2) := by
  have h := (body_exp_bound hx).2
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (x ^ 2 / 2)).le
  have hL : Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2) / 2) - Real.cos x) =
      1 - Real.exp (x ^ 2 / 2) * Real.cos x := by
    rw [mul_sub, ← Real.exp_add, show x ^ 2 / 2 + -(x ^ 2) / 2 = 0 by ring, Real.exp_zero]
  have hR : Real.exp (x ^ 2 / 2) * ((1 / 12 : ℝ) * x ^ 4 * Real.exp (-(x ^ 2) / 5)) =
      (1 / 12 : ℝ) * x ^ 4 * Real.exp ((3 / 10 : ℝ) * x ^ 2) := by
    have he : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2) / 5) = Real.exp ((3 / 10 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (x ^ 2 / 2) * ((1 / 12 : ℝ) * x ^ 4 * Real.exp (-(x ^ 2) / 5))
        = (1 / 12 : ℝ) * x ^ 4 * (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2) / 5)) := by ring
      _ = (1 / 12 : ℝ) * x ^ 4 * Real.exp ((3 / 10 : ℝ) * x ^ 2) := by rw [he]
  linarith

theorem one_sub_exp_mul_cos_le_fifth {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    1 - Real.exp (x ^ 2 / 2) * Real.cos x ≤ (1 / 5 : ℝ) * x ^ 4 * Real.exp (x ^ 2 / 2) := by
  calc 1 - Real.exp (x ^ 2 / 2) * Real.cos x
      ≤ (1 / 12 : ℝ) * x ^ 4 * Real.exp ((3 / 10 : ℝ) * x ^ 2) := one_sub_exp_mul_cos_le_exp310 hx
    _ ≤ (1 / 5 : ℝ) * x ^ 4 * Real.exp (x ^ 2 / 2) := by
        have hexp : Real.exp ((3 / 10 : ℝ) * x ^ 2) ≤ Real.exp (x ^ 2 / 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
        have hx4 : 0 ≤ x ^ 4 := by positivity
        nlinarith [Real.exp_pos ((3 / 10 : ℝ) * x ^ 2)]

/-! ## 3. Finite-Product Telescoping Bounds -/

/-- General telescoping bound for finite products: if `0 ≤ b_i ≤ a_i` on `s`, then
`0 ≤ ∏ a_i - ∏ b_i ≤ ∑_{i ∈ s} (∏_{j ∈ s.erase i} a_j) * (a_i - b_i)`. -/
theorem prod_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hba : ∀ i ∈ s, b i ≤ a i) :
    0 ≤ ∏ i ∈ s, a i - ∏ i ∈ s, b i ∧
    ∏ i ∈ s, a i - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (∏ j ∈ s.erase i, a j) * (a i - b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    have hb_t : ∀ i ∈ t, 0 ≤ b i := fun i hi => hb i (mem_insert_of_mem hi)
    have hba_t : ∀ i ∈ t, b i ≤ a i := fun i hi => hba i (mem_insert_of_mem hi)
    have ha_t : ∀ i ∈ t, 0 ≤ a i := fun i hi => (hb_t i hi).trans (hba_t i hi)
    have hbx : 0 ≤ b x := hb x (mem_insert_self x t)
    have hbax : b x ≤ a x := hba x (mem_insert_self x t)
    have hax : 0 ≤ a x := hbx.trans hbax
    obtain ⟨hnn_t, hle_t⟩ := ih hb_t hba_t
    have hpb_nn : 0 ≤ ∏ i ∈ t, b i := prod_nonneg hb_t
    have hpa_nn : 0 ≤ ∏ i ∈ t, a i := prod_nonneg ha_t
    have hpb_le_pa : ∏ i ∈ t, b i ≤ ∏ i ∈ t, a i := by linarith
    rw [prod_insert hx, prod_insert hx, sum_insert hx, erase_insert hx]
    constructor
    · nlinarith
    · have hstep : a x * ∏ i ∈ t, a i - b x * ∏ i ∈ t, b i =
          (∏ i ∈ t, b i) * (a x - b x) + a x * (∏ i ∈ t, a i - ∏ i ∈ t, b i) := by ring
      rw [hstep]
      have h1 : (∏ i ∈ t, b i) * (a x - b x) ≤ (∏ i ∈ t, a i) * (a x - b x) :=
        mul_le_mul_of_nonneg_right hpb_le_pa (by linarith)
      have h2 : a x * (∏ i ∈ t, a i - ∏ i ∈ t, b i) ≤
          a x * ∑ i ∈ t, (∏ j ∈ t.erase i, a j) * (a i - b i) :=
        mul_le_mul_of_nonneg_left hle_t hax
      have hsum_eq : a x * ∑ i ∈ t, (∏ j ∈ t.erase i, a j) * (a i - b i) =
          ∑ i ∈ t, (∏ j ∈ (insert x t).erase i, a j) * (a i - b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hxi : x ≠ i := fun h => hx (h ▸ hi)
        rw [erase_insert_of_ne hxi, prod_insert (fun h => hx (mem_of_mem_erase h))]
        ring
      linarith

/-- Specialization to `a_i = 1`: for `p_i ∈ [0, 1]`, `1 - ∏ p_i ≤ ∑ (1 - p_i)`. -/
theorem one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    0 ≤ 1 - ∏ i ∈ s, p i ∧ 1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, (1 - p i) := by
  have h := prod_sub_prod_le_sum s (fun _ => 1) p hp0 hp1
  simpa using h

/-! ## 4. Self-Contained Reflected Section Structure `FourierSection ι` -/

/-- Reflected section decomposition `(c, d)` on `ι → Bool` from a balanced monotone Boolean
function `g(x₀, z) = c(z) + x₀ d(z)` along a maximal level-1 coordinate `x₀`. -/
structure FourierSection (ι : Type*) [Fintype ι] [DecidableEq ι] where
  c : (ι → Bool) → ℝ
  d : (ι → Bool) → ℝ
  hc_vals : ∀ z, c z = -1 ∨ c z = 0 ∨ c z = 1
  hd_vals : ∀ z, d z = 0 ∨ d z = 1
  hcd : ∀ z, c z ^ 2 + d z = 1
  hc_bal : E c = 0
  hfib_mono : ∀ i, |fc d {i}| ≤ fc c {i}
  hmax_coord : ∀ i, fc c {i} ≤ E d

namespace FourierSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FourierSection ι)

/-- `β = E[d]`. -/
noncomputable def β : ℝ := E S.d

/-- Level-1 Fourier coefficients of `c`: `a_j = ĉ({j})`. -/
noncomputable def a (j : ι) : ℝ := fc S.c {j}

/-- Level-1 Fourier coefficients of `d`: `d̂(j) = fc d {j}`. -/
noncomputable def dh (j : ι) : ℝ := fc S.d {j}

/-- Linear part of `c`: `Y(z) = ∑_j a_j z_j`. -/
noncomputable def Y : (ι → Bool) → ℝ := radSum S.a

/-- Variance `v = ∑_j a_j² = E[Y²]`. -/
noncomputable def v : ℝ := pow_sum S.a 2

/-- Fourth-power sum `S₄(c) = ∑_j a_j⁴`. -/
noncomputable def S4c : ℝ := pow_sum S.a 4

/-- Level-1 Fourier weight `W₁(d) = ∑_j d̂(j)²`. -/
noncomputable def W1d : ℝ := pow_sum S.dh 2

/-- Cross-correlation `Δ = 2 ∑_j a_j d̂(j)`. -/
noncomputable def Delta : ℝ := 2 * ∑ j : ι, S.a j * S.dh j

/-- Fiber functions `F_+ = c + d` and `F_- = c - d` (both `{-1, +1}`-valued). -/
def Fpos (z : ι → Bool) : ℝ := S.c z + S.d z
def Fneg (z : ι → Bool) : ℝ := S.c z - S.d z

/-- Balanced odd-symmetrizations `F̃_±(x₀, z) = x₀ F_±(x₀ z)` on `Option ι → Bool`. -/
def FtildePos (y : Option ι → Bool) : ℝ :=
  sgn (y none) * S.Fpos (fun i => if y none then y (some i) else !y (some i))

def FtildeNeg (y : Option ι → Bool) : ℝ :=
  sgn (y none) * S.Fneg (fun i => if y none then y (some i) else !y (some i))

/-- Minority binary fiber indicators `h_±(z) = (1 ∓ (c(z) ± d(z))) / 2 ∈ {0, 1}`. -/
noncomputable def hPos (z : ι → Bool) : ℝ := (1 - (S.c z + S.d z)) / 2
noncomputable def hNeg (z : ι → Bool) : ℝ := (1 + (S.c z - S.d z)) / 2

/-- Level-1 coefficient vectors of `F̃_+` and `F̃_-` on `Option ι`. -/
noncomputable def coeffPos : Option ι → ℝ
  | none => S.β
  | some j => S.a j + S.dh j

noncomputable def coeffNeg : Option ι → ℝ
  | none => -S.β
  | some j => S.a j - S.dh j

/-- Fiber level-1 coefficient vectors (omitting `±β x₀`) on `ι`. -/
noncomputable def fibCoeffPos (j : ι) : ℝ := S.a j + S.dh j
noncomputable def fibCoeffNeg (j : ι) : ℝ := S.a j - S.dh j

/-- Level-1 weights `w_± = W₁(F̃_±) = β² + v + W₁(d) ± Δ`. -/
noncomputable def wPos : ℝ := S.β ^ 2 + S.v + S.W1d + S.Delta
noncomputable def wNeg : ℝ := S.β ^ 2 + S.v + S.W1d - S.Delta

/-- Fiber level-1 weights `v_± = W₁(F_±) = v + W₁(d) ± Δ`. -/
noncomputable def vPos : ℝ := S.v + S.W1d + S.Delta
noncomputable def vNeg : ℝ := S.v + S.W1d - S.Delta

lemma abs_c_eq_one_sub_d (z : ι → Bool) : |S.c z| = 1 - S.d z := by
  have h := S.hcd z
  rcases S.hc_vals z with h1 | h1 | h1 <;> rw [h1] at h ⊢ <;> norm_num at h ⊢ <;> linarith

lemma E_c_sq : E (fun z => S.c z ^ 2) = 1 - S.β := by
  have h : (fun z => S.c z ^ 2) = fun z => (1 : ℝ) + (-1 : ℝ) * S.d z :=
    funext fun z => by linarith [S.hcd z]
  rw [h, E_add, E_const, E_smul]; unfold β; ring

lemma E_abs_c : E (fun z => |S.c z|) = 1 - S.β := by
  have h : (fun z => |S.c z|) = fun z => (1 : ℝ) + (-1 : ℝ) * S.d z :=
    funext fun z => by linarith [S.abs_c_eq_one_sub_d z]
  rw [h, E_add, E_const, E_smul]; unfold β; ring

lemma E_d_sq : E (fun z => S.d z ^ 2) = S.β := by
  have h : (fun z => S.d z ^ 2) = S.d := funext fun z => by
    rcases S.hd_vals z with h1 | h1 <;> rw [h1] <;> norm_num
  rw [h]; rfl

lemma β_nonneg : 0 ≤ S.β := by
  unfold β
  rw [← E_const (ι := ι) (0 : ℝ)]
  exact E_mono fun z => by rcases S.hd_vals z with h | h <;> linarith

lemma β_le_one : S.β ≤ 1 := by
  unfold β
  rw [← E_const (ι := ι) (1 : ℝ)]
  exact E_mono fun z => by rcases S.hd_vals z with h | h <;> linarith

lemma a_nonneg (j : ι) : 0 ≤ S.a j :=
  (abs_nonneg _).trans (S.hfib_mono j)

lemma a_le_β (j : ι) : S.a j ≤ S.β := S.hmax_coord j

lemma Fpos_boolean (z : ι → Bool) : S.Fpos z = 1 ∨ S.Fpos z = -1 := by
  unfold Fpos
  have h := S.hcd z
  rcases S.hc_vals z with hc | hc | hc <;> rw [hc] at h ⊢ <;> norm_num at h ⊢
  · right; linarith
  · left; linarith
  · left; linarith

lemma Fneg_boolean (z : ι → Bool) : S.Fneg z = 1 ∨ S.Fneg z = -1 := by
  unfold Fneg
  have h := S.hcd z
  rcases S.hc_vals z with hc | hc | hc <;> rw [hc] at h ⊢ <;> norm_num at h ⊢
  · right; linarith
  · right; linarith
  · left; linarith

lemma FtildePos_boolean (y : Option ι → Bool) : S.FtildePos y = 1 ∨ S.FtildePos y = -1 := by
  unfold FtildePos
  rcases sgn_eq_or (y none) with hs | hs <;>
    rcases S.Fpos_boolean (fun i => if y none then y (some i) else !y (some i)) with hf | hf <;>
    rw [hs, hf] <;> norm_num

lemma FtildeNeg_boolean (y : Option ι → Bool) : S.FtildeNeg y = 1 ∨ S.FtildeNeg y = -1 := by
  unfold FtildeNeg
  rcases sgn_eq_or (y none) with hs | hs <;>
    rcases S.Fneg_boolean (fun i => if y none then y (some i) else !y (some i)) with hf | hf <;>
    rw [hs, hf] <;> norm_num

lemma fc_Fpos_singleton (j : ι) : fc S.Fpos {j} = S.a j + S.dh j := by
  unfold fc Fpos a dh
  have h : (fun z => (S.c z + S.d z) * chi {j} z) = fun z => S.c z * chi {j} z + S.d z * chi {j} z :=
    funext fun z => by ring
  rw [h, E_add]; rfl

lemma fc_Fneg_singleton (j : ι) : fc S.Fneg {j} = S.a j - S.dh j := by
  unfold fc Fneg a dh
  have h : (fun z => (S.c z - S.d z) * chi {j} z) =
      fun z => S.c z * chi {j} z + (-1 : ℝ) * (S.d z * chi {j} z) := funext fun z => by ring
  rw [h, E_add, E_smul]; change E (fun z => S.c z * chi {j} z) + -1 * E (fun z => S.d z * chi {j} z) =
    E (fun z => S.c z * chi {j} z) - E (fun z => S.d z * chi {j} z); ring

lemma E_Fpos : E S.Fpos = S.β := by
  unfold Fpos β; rw [E_add, S.hc_bal, zero_add]

lemma E_Fneg : E S.Fneg = -S.β := by
  unfold Fneg β
  have h : (fun z => S.c z - S.d z) = fun z => S.c z + (-1 : ℝ) * S.d z := funext fun z => by ring
  rw [h, E_add, E_smul, S.hc_bal]; ring

lemma fc_FtildePos (o : Option ι) : fc S.FtildePos {o} = S.coeffPos o := by
  unfold fc FtildePos
  rw [E_option]
  cases o with
  | none =>
    simp only [coeffPos, chi_singleton, ocons_none, ocons_some, sgn, ↓reduceIte, Bool.false_eq_true]
    have hT : (fun x : ι → Bool => (1 : ℝ) * S.Fpos (fun i => x i) * 1) = S.Fpos :=
      funext fun x => by ring
    have hF : (fun x : ι → Bool => (-1 : ℝ) * S.Fpos (fun i => !x i) * -1) =
        fun x => S.Fpos (fun i => !x i) := funext fun x => by ring
    rw [hT, hF, E_comp_not, S.E_Fpos]; ring
  | some j =>
    have hT : (fun x : ι → Bool =>
        sgn (ocons true x none) * S.Fpos (fun i => if ocons true x none then ocons true x (some i) else !ocons true x (some i)) *
          chi {some j} (ocons true x)) =
        fun x => S.Fpos x * chi {j} x := funext fun x => by
      cases hx : x j <;> simp [ocons_none, ocons_some, chi_singleton, sgn, hx]
    have hF : (fun x : ι → Bool =>
        sgn (ocons false x none) * S.Fpos (fun i => if ocons false x none then ocons false x (some i) else !ocons false x (some i)) *
          chi {some j} (ocons false x)) =
        fun x => S.Fpos (fun i => !x i) * chi {j} (fun i => !x i) := funext fun x => by
      simp only [ocons_none, ocons_some, chi_singleton, Bool.false_eq_true, ↓reduceIte]
      cases x j <;> simp [sgn]
    rw [hT, hF, E_comp_not (fun x => S.Fpos x * chi {j} x)]
    change (fc S.Fpos {j} + fc S.Fpos {j}) / 2 = S.a j + S.dh j
    rw [S.fc_Fpos_singleton]; ring

lemma fc_FtildeNeg (o : Option ι) : fc S.FtildeNeg {o} = S.coeffNeg o := by
  unfold fc FtildeNeg
  rw [E_option]
  cases o with
  | none =>
    simp only [coeffNeg, chi_singleton, ocons_none, ocons_some, sgn, ↓reduceIte, Bool.false_eq_true]
    have hT : (fun x : ι → Bool => (1 : ℝ) * S.Fneg (fun i => x i) * 1) = S.Fneg :=
      funext fun x => by ring
    have hF : (fun x : ι → Bool => (-1 : ℝ) * S.Fneg (fun i => !x i) * -1) =
        fun x => S.Fneg (fun i => !x i) := funext fun x => by ring
    rw [hT, hF, E_comp_not, S.E_Fneg]; ring
  | some j =>
    have hT : (fun x : ι → Bool =>
        sgn (ocons true x none) * S.Fneg (fun i => if ocons true x none then ocons true x (some i) else !ocons true x (some i)) *
          chi {some j} (ocons true x)) =
        fun x => S.Fneg x * chi {j} x := funext fun x => by
      cases hx : x j <;> simp [ocons_none, ocons_some, chi_singleton, sgn, hx]
    have hF : (fun x : ι → Bool =>
        sgn (ocons false x none) * S.Fneg (fun i => if ocons false x none then ocons false x (some i) else !ocons false x (some i)) *
          chi {some j} (ocons false x)) =
        fun x => S.Fneg (fun i => !x i) * chi {j} (fun i => !x i) := funext fun x => by
      simp only [ocons_none, ocons_some, chi_singleton, Bool.false_eq_true, ↓reduceIte]
      cases x j <;> simp [sgn]
    rw [hT, hF, E_comp_not (fun x => S.Fneg x * chi {j} x)]
    change (fc S.Fneg {j} + fc S.Fneg {j}) / 2 = S.a j - S.dh j
    rw [S.fc_Fneg_singleton]; ring

lemma sum_coeffPos_sq : pow_sum S.coeffPos 2 = S.wPos := by
  unfold wPos v W1d Delta pow_sum
  rw [Fintype.sum_option]
  simp only [coeffPos]
  have hsum : ∑ j : ι, (S.a j + S.dh j) ^ 2 =
      ∑ j : ι, S.a j ^ 2 + ∑ j : ι, S.dh j ^ 2 + 2 * ∑ j : ι, S.a j * S.dh j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]; ring

lemma sum_coeffNeg_sq : pow_sum S.coeffNeg 2 = S.wNeg := by
  unfold wNeg v W1d Delta pow_sum
  rw [Fintype.sum_option]
  simp only [coeffNeg]
  have hsum : ∑ j : ι, (S.a j - S.dh j) ^ 2 =
      ∑ j : ι, S.a j ^ 2 + ∑ j : ι, S.dh j ^ 2 - 2 * ∑ j : ι, S.a j * S.dh j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]; ring

lemma sum_fibCoeffPos_sq : pow_sum S.fibCoeffPos 2 = S.vPos := by
  unfold vPos v W1d Delta fibCoeffPos pow_sum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sum_fibCoeffNeg_sq : pow_sum S.fibCoeffNeg 2 = S.vNeg := by
  unfold vNeg v W1d Delta fibCoeffNeg pow_sum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma wPos_le_one : S.wPos ≤ 1 := by
  rw [← S.sum_coeffPos_sq]
  have hparseval : ∑ T : Finset (Option ι), fc S.FtildePos T ^ 2 = 1 :=
    sum_fc_sq_of_isBoolean S.FtildePos_boolean
  have hW1 : pow_sum S.coeffPos 2 =
      ∑ T ∈ (Finset.univ : Finset (Option ι)).image (fun o => ({o} : Finset (Option ι))),
        fc S.FtildePos T ^ 2 := by
    unfold pow_sum
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    exact Finset.sum_congr rfl fun o _ => by rw [S.fc_FtildePos o]
  rw [hW1, ← hparseval]
  exact Finset.sum_le_univ_sum_of_nonneg fun T => sq_nonneg _

lemma wNeg_le_one : S.wNeg ≤ 1 := by
  rw [← S.sum_coeffNeg_sq]
  have hparseval : ∑ T : Finset (Option ι), fc S.FtildeNeg T ^ 2 = 1 :=
    sum_fc_sq_of_isBoolean S.FtildeNeg_boolean
  have hW1 : pow_sum S.coeffNeg 2 =
      ∑ T ∈ (Finset.univ : Finset (Option ι)).image (fun o => ({o} : Finset (Option ι))),
        fc S.FtildeNeg T ^ 2 := by
    unfold pow_sum
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    exact Finset.sum_congr rfl fun o _ => by rw [S.fc_FtildeNeg o]
  rw [hW1, ← hparseval]
  exact Finset.sum_le_univ_sum_of_nonneg fun T => sq_nonneg _

lemma abs_Delta_le_two_sqrt : |S.Delta| ≤ 2 * Real.sqrt (S.v * S.W1d) := by
  unfold Delta v W1d pow_sum
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ S.a S.dh
  have hnn : 0 ≤ (∑ j : ι, S.a j ^ 2) * (∑ j : ι, S.dh j ^ 2) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq : |∑ j : ι, S.a j * S.dh j| ^ 2 ≤ (Real.sqrt ((∑ j : ι, S.a j ^ 2) * ∑ j : ι, S.dh j ^ 2)) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt hnn]; exact hcs
  nlinarith [abs_nonneg (∑ j : ι, S.a j * S.dh j), Real.sqrt_nonneg ((∑ j : ι, S.a j ^ 2) * ∑ j : ι, S.dh j ^ 2)]

lemma abs_Delta_le_budget : |S.Delta| ≤ 1 - S.β ^ 2 - S.v - S.W1d := by
  have hp := S.wPos_le_one
  have hm := S.wNeg_le_one
  unfold wPos at hp
  unfold wNeg at hm
  rw [abs_le]; constructor <;> linarith

lemma E_FtildePos_mul_radSum :
    E (fun y => S.FtildePos y * radSum S.coeffPos y) = S.wPos := by
  rw [← S.sum_coeffPos_sq]
  unfold radSum pow_sum
  have h : (fun y : Option ι → Bool => S.FtildePos y * ∑ o : Option ι, S.coeffPos o * sgn (y o)) =
      fun y => ∑ o : Option ι, S.coeffPos o * (S.FtildePos y * chi {o} y) := by
    funext y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_
    rw [chi_singleton]; ring
  rw [h, E_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [E_smul]; change S.coeffPos o * fc S.FtildePos {o} = S.coeffPos o ^ 2
  rw [S.fc_FtildePos o, sq]

lemma E_FtildeNeg_mul_radSum :
    E (fun y => S.FtildeNeg y * radSum S.coeffNeg y) = S.wNeg := by
  rw [← S.sum_coeffNeg_sq]
  unfold radSum pow_sum
  have h : (fun y : Option ι → Bool => S.FtildeNeg y * ∑ o : Option ι, S.coeffNeg o * sgn (y o)) =
      fun y => ∑ o : Option ι, S.coeffNeg o * (S.FtildeNeg y * chi {o} y) := by
    funext y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_
    rw [chi_singleton]; ring
  rw [h, E_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [E_smul]; change S.coeffNeg o * fc S.FtildeNeg {o} = S.coeffNeg o ^ 2
  rw [S.fc_FtildeNeg o, sq]

/-- Exact fourth-moment sum identity (eq. (1646)):
`S₄(F̃₊) + S₄(F̃₋) = 2 β⁴ + 2 S₄(c) + 12 ∑ aⱼ² d̂(j)² + 2 ∑ d̂(j)⁴`. -/
theorem S4_Ftilde_sum :
    pow_sum S.coeffPos 4 + pow_sum S.coeffNeg 4 =
      2 * S.β ^ 4 + 2 * S.S4c + 12 * ∑ j : ι, S.a j ^ 2 * S.dh j ^ 2 +
        2 * ∑ j : ι, S.dh j ^ 4 := by
  unfold S4c pow_sum
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [coeffPos, coeffNeg]
  have hsum : ∑ j : ι, (S.a j + S.dh j) ^ 4 + ∑ j : ι, (S.a j - S.dh j) ^ 4 =
      2 * ∑ j : ι, S.a j ^ 4 + 12 * ∑ j : ι, S.a j ^ 2 * S.dh j ^ 2 + 2 * ∑ j : ι, S.dh j ^ 4 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith [show (-S.β) ^ 4 = S.β ^ 4 by ring]

/-- Fiber fourth-moment sum identity (omitting `2 β⁴` padding, Section 4.3):
`S₄(F₊) + S₄(F₋) = 2 S₄(c) + 12 ∑ aⱼ² d̂(j)² + 2 ∑ d̂(j)⁴`. -/
theorem S4_fib_sum :
    pow_sum S.fibCoeffPos 4 + pow_sum S.fibCoeffNeg 4 =
      2 * S.S4c + 12 * ∑ j : ι, S.a j ^ 2 * S.dh j ^ 2 + 2 * ∑ j : ι, S.dh j ^ 4 := by
  unfold S4c fibCoeffPos fibCoeffNeg pow_sum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Minority fiber indicator properties (Section 4.3). -/
lemma hPos_vals (z : ι → Bool) : S.hPos z = 0 ∨ S.hPos z = 1 := by
  unfold hPos
  rcases S.Fpos_boolean z with h | h <;> unfold Fpos at h <;> rw [h] <;> norm_num

lemma hNeg_vals (z : ι → Bool) : S.hNeg z = 0 ∨ S.hNeg z = 1 := by
  unfold hNeg
  rcases S.Fneg_boolean z with h | h <;> unfold Fneg at h <;> rw [h] <;> norm_num

lemma E_hPos : E S.hPos = (1 - S.β) / 2 := by
  have h : S.hPos = fun z => (1 / 2 : ℝ) + (-1 / 2 : ℝ) * S.Fpos z :=
    funext fun z => by unfold hPos Fpos; ring
  rw [h, E_add, E_const, E_smul, S.E_Fpos]; ring

lemma E_hNeg : E S.hNeg = (1 - S.β) / 2 := by
  have h : S.hNeg = fun z => (1 / 2 : ℝ) + (1 / 2 : ℝ) * S.Fneg z :=
    funext fun z => by unfold hNeg Fneg; ring
  rw [h, E_add, E_const, E_smul, S.E_Fneg]; ring

lemma fc_hPos_singleton (j : ι) : fc S.hPos {j} = -(S.a j + S.dh j) / 2 := by
  unfold fc
  have h : (fun z => S.hPos z * chi {j} z) =
      fun z => (1 / 2 : ℝ) * chi {j} z + (-1 / 2 : ℝ) * (S.Fpos z * chi {j} z) :=
    funext fun z => by unfold hPos Fpos; ring
  have hchi0 : E (chi ({j} : Finset ι)) = 0 := by
    have := E_chi_mul_chi ({j} : Finset ι) ∅
    simp [chi_empty] at this
    exact this
  rw [h, E_add, E_smul, E_smul, hchi0]
  change (1 / 2 : ℝ) * 0 + (-1 / 2 : ℝ) * fc S.Fpos {j} = -(S.a j + S.dh j) / 2
  rw [S.fc_Fpos_singleton]; ring

lemma fc_hNeg_singleton (j : ι) : fc S.hNeg {j} = (S.a j - S.dh j) / 2 := by
  unfold fc
  have h : (fun z => S.hNeg z * chi {j} z) =
      fun z => (1 / 2 : ℝ) * chi {j} z + (1 / 2 : ℝ) * (S.Fneg z * chi {j} z) :=
    funext fun z => by unfold hNeg Fneg; ring
  have hchi0 : E (chi ({j} : Finset ι)) = 0 := by
    have := E_chi_mul_chi ({j} : Finset ι) ∅
    simp [chi_empty] at this
    exact this
  rw [h, E_add, E_smul, E_smul, hchi0]
  change (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * fc S.Fneg {j} = (S.a j - S.dh j) / 2
  rw [S.fc_Fneg_singleton]; ring

lemma fibCoeffPos_le_one_sub_β (j : ι) : |S.fibCoeffPos j| ≤ 1 - S.β := by
  have hfc := S.fc_hPos_singleton j
  have hbd : |fc S.hPos {j}| ≤ E S.hPos := by
    unfold fc
    have hle : |E (fun z => S.hPos z * chi {j} z)| ≤ E (fun z => |S.hPos z * chi {j} z|) := by
      unfold E
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Fintype.card ι)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have heq : (fun z => |S.hPos z * chi {j} z|) = S.hPos := funext fun z => by
      rw [abs_mul, chi_singleton]
      have hs : |sgn (z j)| = 1 := by rcases sgn_eq_or (z j) with h | h <;> simp [h]
      rw [hs, mul_one, abs_of_nonneg (by rcases S.hPos_vals z with h | h <;> linarith)]
    rw [heq] at hle; exact hle
  rw [hfc, S.E_hPos, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
  unfold fibCoeffPos; linarith

lemma fibCoeffNeg_le_one_sub_β (j : ι) : |S.fibCoeffNeg j| ≤ 1 - S.β := by
  have hfc := S.fc_hNeg_singleton j
  have hbd : |fc S.hNeg {j}| ≤ E S.hNeg := by
    unfold fc
    have hle : |E (fun z => S.hNeg z * chi {j} z)| ≤ E (fun z => |S.hNeg z * chi {j} z|) := by
      unfold E
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Fintype.card ι)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have heq : (fun z => |S.hNeg z * chi {j} z|) = S.hNeg := funext fun z => by
      rw [abs_mul, chi_singleton]
      have hs : |sgn (z j)| = 1 := by rcases sgn_eq_or (z j) with h | h <;> simp [h]
      rw [hs, mul_one, abs_of_nonneg (by rcases S.hNeg_vals z with h | h <;> linarith)]
    rw [heq] at hle; exact hle
  rw [hfc, S.E_hNeg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
  unfold fibCoeffNeg; linarith

/-- Exact fourth moment of the linear part `Y = ∑ a_j z_j`: `E[Y⁴] = 3 v² - 2 S₄(c)`. -/
theorem E_Y_pow_four : E (fun z => S.Y z ^ 4) = 3 * S.v ^ 2 - 2 * S.S4c := by
  unfold Y v S4c
  exact E_radSum_pow_four S.a

/-- Parseval budget for `c`: `E[(c - Y)²] = 1 - β - v`, and hence `β + v ≤ 1`. -/
theorem E_c_sub_Y_sq : E (fun z => (S.c z - S.Y z) ^ 2) = 1 - S.β - S.v := by
  have hY_sq : E (fun z => S.Y z ^ 2) = S.v := E_radSum_pow_two S.a
  have hcY : E (fun z => S.c z * S.Y z) = S.v := by
    unfold Y radSum v pow_sum
    have h : (fun z => S.c z * ∑ j : ι, S.a j * sgn (z j)) =
        fun z => ∑ j : ι, S.a j * (S.c z * chi {j} z) := by
      funext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [chi_singleton]; ring
    rw [h, E_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [E_smul]; change S.a j * S.a j = S.a j ^ 2; ring
  have hsp : (fun z => (S.c z - S.Y z) ^ 2) =
      fun z => S.c z ^ 2 + (-2 : ℝ) * (S.c z * S.Y z) + S.Y z ^ 2 := funext fun z => by ring
  rw [hsp, E_add, E_add, E_smul, S.E_c_sq, hcY, hY_sq]; ring

lemma β_add_v_le_one : S.β + S.v ≤ 1 := by
  have hnn : 0 ≤ E (fun z => (S.c z - S.Y z) ^ 2) := by
    rw [← E_const (ι := ι) (0 : ℝ)]; exact E_mono fun z => sq_nonneg _
  linarith [S.E_c_sub_Y_sq]

end FourierSection

/-- Construct a `FourierSection ι` from any balanced monotone Boolean function
`g : (Option ι → Bool) → ℝ` whose maximal level-1 Fourier coefficient is at `none`. -/
noncomputable def FourierSection.ofBalancedMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Option ι → Bool) → ℝ)
    (hbal : E g = 0) (hbool : IsBoolean g) (hmono : Monotone g)
    (hmax : ∀ i : ι, fc g {some i} ≤ fc g {none}) : FourierSection ι where
  c := fun z => (g (ocons true z) + g (ocons false z)) / 2
  d := fun z => (g (ocons true z) - g (ocons false z)) / 2
  hc_vals := fun z => by
    rcases hbool (ocons true z) with h1 | h1 <;> rcases hbool (ocons false z) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  hd_vals := fun z => by
    have hle : g (ocons false z) ≤ g (ocons true z) :=
      hmono fun o => by cases o <;> simp [ocons]
    rcases hbool (ocons true z) with h1 | h1 <;> rcases hbool (ocons false z) with h2 | h2 <;>
      rw [h1, h2] at hle ⊢ <;> first | linarith | norm_num
  hcd := fun z => by
    have hle : g (ocons false z) ≤ g (ocons true z) :=
      hmono fun o => by cases o <;> simp [ocons]
    rcases hbool (ocons true z) with h1 | h1 <;> rcases hbool (ocons false z) with h2 | h2 <;>
      rw [h1, h2] at hle ⊢ <;> first | linarith | norm_num
  hc_bal := by
    have h := hbal
    rw [E_option] at h
    have hrew : (fun z => (g (ocons true z) + g (ocons false z)) / 2) =
        fun z => (1 / 2 : ℝ) * g (ocons true z) + (1 / 2 : ℝ) * g (ocons false z) :=
      funext fun z => by ring
    rw [hrew, E_add, E_smul, E_smul]; linarith
  hfib_mono := fun i => by
    have hmono_b : ∀ b : Bool, 0 ≤ fc (fun z => g (ocons b z)) {i} := by
      intro b
      let swap : (ι → Bool) → (ι → Bool) := fun z j => if j = i then !z i else z j
      have hswap_inv : Function.Involutive swap := fun z => by
        funext j; dsimp only [swap]; by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      have hsum : E (fun z => g (ocons b z) * chi {i} z) =
          E (fun z => (g (ocons b z) * sgn (z i) + g (ocons b (swap z)) * sgn (swap z i)) / 2) := by
        have hcomp : E (fun z => g (ocons b (swap z)) * sgn (swap z i)) =
            E (fun z => g (ocons b z) * sgn (z i)) := by
          unfold E; congr 1
          exact Fintype.sum_bijective swap hswap_inv.bijective _ _ fun _ => rfl
        have hrew : (fun z => (g (ocons b z) * sgn (z i) + g (ocons b (swap z)) * sgn (swap z i)) / 2) =
            fun z => (1 / 2 : ℝ) * (g (ocons b z) * sgn (z i)) +
              (1 / 2 : ℝ) * (g (ocons b (swap z)) * sgn (swap z i)) := funext fun z => by ring
        rw [hrew, E_add, E_smul, E_smul, hcomp]
        simp_rw [chi_singleton]; ring
      unfold fc; rw [hsum, ← E_const (ι := ι) (0 : ℝ)]
      refine E_mono fun z => ?_
      dsimp only [swap]
      cases hzi : z i
      · simp only [sgn, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        have hle : g (ocons b z) ≤ g (ocons b (fun j => if j = i then true else z j)) :=
          hmono fun o => by
            cases o with
            | none => simp [ocons_none]
            | some j => simp only [ocons_some]; split_ifs with hj <;> simp [hj, hzi]
        linarith
      · simp only [sgn, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        have hle : g (ocons b (fun j => if j = i then false else z j)) ≤ g (ocons b z) :=
          hmono fun o => by
            cases o with
            | none => simp [ocons_none]
            | some j => simp only [ocons_some]; split_ifs with hj <;> simp [hj, hzi]
        linarith
    have hplus : fc (fun z => (g (ocons true z) + g (ocons false z)) / 2) {i} +
        fc (fun z => (g (ocons true z) - g (ocons false z)) / 2) {i} =
        fc (fun z => g (ocons true z)) {i} := by
      unfold fc; rw [← E_add]; congr 1; funext z; ring
    have hminus : fc (fun z => (g (ocons true z) + g (ocons false z)) / 2) {i} -
        fc (fun z => (g (ocons true z) - g (ocons false z)) / 2) {i} =
        fc (fun z => g (ocons false z)) {i} := by
      have h : fc (fun z => (g (ocons true z) + g (ocons false z)) / 2) {i} -
          fc (fun z => (g (ocons true z) - g (ocons false z)) / 2) {i} =
          E (fun z => (g (ocons true z) + g (ocons false z)) / 2 * chi {i} z +
            (-1 : ℝ) * ((g (ocons true z) - g (ocons false z)) / 2 * chi {i} z)) := by
        rw [E_add, E_smul]; unfold fc; ring
      rw [h]; unfold fc; congr 1; funext z; ring
    have h1 := hmono_b true
    have h2 := hmono_b false
    rw [abs_le]; constructor <;> linarith
  hmax_coord := fun i => by
    have hc_eq : fc (fun z => (g (ocons true z) + g (ocons false z)) / 2) {i} = fc g {some i} := by
      unfold fc; rw [E_option]
      have hT : (fun z => g (ocons true z) * chi {some i} (ocons true z)) =
          fun z => g (ocons true z) * chi {i} z := funext fun z => by simp [chi_singleton, ocons_some]
      have hF : (fun z => g (ocons false z) * chi {some i} (ocons false z)) =
          fun z => g (ocons false z) * chi {i} z := funext fun z => by simp [chi_singleton, ocons_some]
      rw [hT, hF]
      have hrew : (fun z => (g (ocons true z) + g (ocons false z)) / 2 * chi {i} z) =
          fun z => (1 / 2 : ℝ) * (g (ocons true z) * chi {i} z) +
            (1 / 2 : ℝ) * (g (ocons false z) * chi {i} z) := funext fun z => by ring
      rw [hrew, E_add, E_smul, E_smul]; ring
    have hd_eq : E (fun z => (g (ocons true z) - g (ocons false z)) / 2) = fc g {none} := by
      unfold fc; rw [E_option]
      have hT : (fun z => g (ocons true z) * chi {none} (ocons true z)) =
          fun z => g (ocons true z) := funext fun z => by simp [chi_singleton, ocons_none, sgn]
      have hF : (fun z => g (ocons false z) * chi {none} (ocons false z)) =
          fun z => (-1 : ℝ) * g (ocons false z) := funext fun z => by simp [chi_singleton, ocons_none, sgn]
      rw [hT, hF, E_smul]
      have hrew : (fun z => (g (ocons true z) - g (ocons false z)) / 2) =
          fun z => (1 / 2 : ℝ) * g (ocons true z) + (-1 / 2 : ℝ) * g (ocons false z) :=
        funext fun z => by ring
      rw [hrew, E_add, E_smul, E_smul]; ring
    rw [hc_eq, hd_eq]; exact hmax i

end YuQ9.Fourier


