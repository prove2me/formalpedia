-- Prove2me | Definitions.hex_81.hex_8c.Def_YuQ9_SpecSanity
-- name    : YuQ9_SpecSanity
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T19:49:13.336594+00:00
-- url     : https://prove2.me/theorems/818c7c94-aba8-558b-8c12-b544b5fa7a6b
-- title:
--   YuQ9.SpecSanity: verbatim lift of upstream YuQ9/SpecSanity.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/SpecSanity.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 44 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Mathlib
import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_a7.hex_9c.Def_YuHalf_SpecSanity
import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.SpecSanity`: Non-Vacuity, Normalization Identities, Strict Convexity/Concavity, and Boundary Checks

Standalone verification of the basic analytic properties and normalization identities of the
functionals `Sq`, `F9`, and `h2` defined in `YuQ9/Spec.lean`:

* **Normalization identities:**
  - `Sq (1 / 2) t = YuHalf.Spec.D t` for all `|t| ≤ 1` (`Sq_half_eq_D`)
  - `256 * Sq 9 t - 1 = F9 t` for all `t : ℝ` (`two_five_six_mul_Sq_nine_sub_one`)
  - `h2 p = Real.binEntropy p` for all `p : ℝ` (`h2_eq_binEntropy`)
* **Strict convexity / concavity & monotonicity on `[0, 1]`:**
  - `Sq q` is strictly convex on `[-1, 1]` and strictly increasing on `[0, 1]` for `q > 1`
  - `Sq q` is strictly concave on `[-1, 1]` and strictly decreasing on `[0, 1]` for `q ∈ (0, 1)`
  - `F9` is strictly convex on `ℝ` (and `[-1, 1]`) and strictly increasing on `[0, ∞)`
  - `t ↦ h2 ((1 + t) / 2)` is strictly concave on `[-1, 1]` and strictly decreasing on `[0, 1]`
* **Boundary and non-vacuity checks:**
  - `N = 0`, `N = 1`, `ρ = 0`, `|ρ| = 1`, dictators, and the explicit `N = 2` parity non-dictator.
-/

namespace YuQ9.SpecSanity

open YuQ9.Spec

/-! ## Elementary Values and Symmetry of `Sq`, `F9`, and `h2` -/

theorem Sq_neg (q t : ℝ) : Sq q (-t) = Sq q t := by
  unfold Sq
  have h1 : (1 + -t) / 2 = (1 - t) / 2 := by ring
  have h2 : (1 - -t) / 2 = (1 + t) / 2 := by ring
  rw [h1, h2, add_comm]

theorem Sq_abs (q t : ℝ) : Sq q |t| = Sq q t := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Sq_neg]

theorem Sq_zero_exp {t : ℝ} : Sq 0 t = 2 := by
  unfold Sq
  simp only [Real.rpow_zero]
  norm_num

theorem Sq_one_exp (t : ℝ) : Sq 1 t = 1 := by
  unfold Sq
  simp only [Real.rpow_one]
  ring

theorem Sq_two_exp (t : ℝ) : Sq 2 t = (1 + t ^ 2) / 2 := by
  unfold Sq
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  ring

theorem Sq_at_zero (q : ℝ) : Sq q 0 = 2 * (1 / 2 : ℝ) ^ q := by
  unfold Sq
  norm_num
  ring

theorem Sq_at_one {q : ℝ} (hq : q ≠ 0) : Sq q 1 = 1 := by
  unfold Sq
  norm_num [Real.zero_rpow hq]

theorem Sq_at_neg_one {q : ℝ} (hq : q ≠ 0) : Sq q (-1) = 1 := by
  rw [Sq_neg, Sq_at_one hq]

theorem F9_neg (t : ℝ) : F9 (-t) = F9 t := by
  unfold F9
  ring

theorem F9_abs (t : ℝ) : F9 |t| = F9 t := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, F9_neg]

theorem F9_zero : F9 0 = 0 := by norm_num [F9]
theorem F9_one : F9 1 = 255 := by norm_num [F9]
theorem F9_neg_one : F9 (-1) = 255 := by norm_num [F9]

theorem h2_one_sub (p : ℝ) : h2 (1 - p) = h2 p := by
  unfold h2
  have h1 : 1 - (1 - p) = p := by ring
  rw [h1, add_comm]

theorem h2_half_neg (t : ℝ) : h2 ((1 + -t) / 2) = h2 ((1 + t) / 2) := by
  have h1 : (1 + -t) / 2 = 1 - (1 + t) / 2 := by ring
  rw [h1, h2_one_sub]

theorem h2_half_abs (t : ℝ) : h2 ((1 + |t|) / 2) = h2 ((1 + t) / 2) := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, h2_half_neg]

theorem h2_zero : h2 0 = 0 := by norm_num [h2]
theorem h2_one : h2 1 = 0 := by norm_num [h2]

theorem h2_half : h2 (1 / 2) = Real.log 2 := by
  unfold h2
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

/-! ## Normalization Identities -/

/-- Exact match with `YuHalf.Spec.D` at `q = 1/2` on `[-1, 1]`: `S_{1/2}(t) = D(t)`. -/
theorem Sq_half_eq_D {t : ℝ} (ht : |t| ≤ 1) : Sq (1 / 2) t = YuHalf.Spec.D t := by
  rw [YuHalf.SpecSanity.D_eq_add_sqrt ht]
  unfold Sq
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- Exact polynomial identity at `q = 9`: `256 S_9(t) - 1 = F_9(t)` for every `t : ℝ`. -/
theorem two_five_six_mul_Sq_nine_sub_one (t : ℝ) : 256 * Sq 9 t - 1 = F9 t := by
  unfold Sq F9
  rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- Equivalent form: `Sq 9 t = (F9 t + 1) / 256`. -/
theorem Sq_nine_eq (t : ℝ) : Sq 9 t = (F9 t + 1) / 256 := by
  linarith [two_five_six_mul_Sq_nine_sub_one t]

/-- Exact match between `YuQ9.Spec.h2` and Mathlib's `Real.binEntropy`. -/
theorem h2_eq_binEntropy (p : ℝ) : h2 p = Real.binEntropy p := by
  unfold h2 Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  ring

theorem h2_eq_binEntropy_fun : h2 = Real.binEntropy :=
  funext h2_eq_binEntropy

/-! ## Strict Convexity, Strict Concavity, and Monotonicity on `[0, 1]` -/

/-- Composition of a strictly convex function on `[0, ∞)` with `t ↦ (1 + c * t) / 2` (`c = ±1`). -/
private lemma strictConvexOn_comp_half_affine {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    StrictConvexOn ℝ (Set.Icc (-1) 1) (fun t : ℝ => f ((1 + c * t) / 2)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hcx : 0 ≤ (1 + c * x) / 2 := by
    rcases hc with rfl | rfl <;> linarith [hx.1, hx.2]
  have hcy : 0 ≤ (1 + c * y) / 2 := by
    rcases hc with rfl | rfl <;> linarith [hy.1, hy.2]
  have hne : (1 + c * x) / 2 ≠ (1 + c * y) / 2 := by
    intro h; apply hxy; rcases hc with rfl | rfl <;> linarith
  have h := hf.2 (Set.mem_Ici.2 hcx) (Set.mem_Ici.2 hcy) hne ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have he : (1 + c * (a * x + b * y)) / 2 = a * ((1 + c * x) / 2) + b * ((1 + c * y) / 2) := by
    linear_combination (-1 / 2 : ℝ) * hab
  rw [he]
  exact h

/-- Composition of a strictly concave function on `[0, ∞)` with `t ↦ (1 + c * t) / 2` (`c = ±1`). -/
private lemma strictConcaveOn_comp_half_affine {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ici 0) f) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    StrictConcaveOn ℝ (Set.Icc (-1) 1) (fun t : ℝ => f ((1 + c * t) / 2)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hcx : 0 ≤ (1 + c * x) / 2 := by
    rcases hc with rfl | rfl <;> linarith [hx.1, hx.2]
  have hcy : 0 ≤ (1 + c * y) / 2 := by
    rcases hc with rfl | rfl <;> linarith [hy.1, hy.2]
  have hne : (1 + c * x) / 2 ≠ (1 + c * y) / 2 := by
    intro h; apply hxy; rcases hc with rfl | rfl <;> linarith
  have h := hf.2 (Set.mem_Ici.2 hcx) (Set.mem_Ici.2 hcy) hne ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have he : (1 + c * (a * x + b * y)) / 2 = a * ((1 + c * x) / 2) + b * ((1 + c * y) / 2) := by
    linear_combination (-1 / 2 : ℝ) * hab
  rw [he]
  exact h

/-- For `q > 1`, `Sq q` is strictly convex on `[-1, 1]`. -/
theorem strictConvexOn_Sq {q : ℝ} (hq : 1 < q) :
    StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q) := by
  have h1 := strictConvexOn_comp_half_affine (strictConvexOn_rpow hq) (Or.inl rfl)
  have h2 := strictConvexOn_comp_half_affine (strictConvexOn_rpow hq) (Or.inr rfl)
  refine (h1.add h2).congr ?_
  intro t _
  simp only [Pi.add_apply, one_mul, neg_one_mul, ← sub_eq_add_neg, Sq]

/-- For `0 < q < 1`, `Sq q` is strictly concave on `[-1, 1]`. -/
theorem strictConcaveOn_Sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictConcaveOn ℝ (Set.Icc (-1) 1) (Sq q) := by
  have h1 := strictConcaveOn_comp_half_affine (Real.strictConcaveOn_rpow hq0 hq1) (Or.inl rfl)
  have h2 := strictConcaveOn_comp_half_affine (Real.strictConcaveOn_rpow hq0 hq1) (Or.inr rfl)
  refine (h1.add h2).congr ?_
  intro t _
  simp only [Pi.add_apply, one_mul, neg_one_mul, ← sub_eq_add_neg, Sq]

/-- `F9` is strictly convex on all of `ℝ`. -/
theorem strictConvexOn_F9 : StrictConvexOn ℝ Set.univ F9 := by
  have hsq : StrictConvexOn ℝ Set.univ (fun t : ℝ => t ^ 2) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    simp only [smul_eq_mul]
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    have hpos : 0 < a * b * (x - y) ^ 2 := by
      have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
      positivity
    linarith
  have heven_pow : ∀ n : ℕ, 1 < n → Even n → ConvexOn ℝ Set.univ (fun t : ℝ => t ^ n) := by
    intro n hn hev
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hpow : ∀ t : ℝ, t ^ n = |t| ^ (n : ℝ) := fun t => by
      rw [Real.rpow_natCast]
      obtain ⟨k, rfl⟩ := hev
      rw [← two_mul, pow_mul, pow_mul, sq_abs]
    rw [hpow (a * x + b * y), hpow x, hpow y]
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    calc |a * x + b * y| ^ (n : ℝ)
        ≤ (a * |x| + b * |y|) ^ (n : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _)
            (by simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y))
            hnn
      _ ≤ a * |x| ^ (n : ℝ) + b * |y| ^ (n : ℝ) := by
          simpa [smul_eq_mul] using
            (strictConvexOn_rpow hn1).convexOn.2
              (Set.mem_Ici.2 (abs_nonneg x)) (Set.mem_Ici.2 (abs_nonneg y)) ha hb hab
  refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have s2 := hsq.2 hx hy hxy ha hb hab
  have s4 := (heven_pow 4 (by norm_num) (by decide)).2 hx hy ha.le hb.le hab
  have s6 := (heven_pow 6 (by norm_num) (by decide)).2 hx hy ha.le hb.le hab
  have s8 := (heven_pow 8 (by norm_num) (by decide)).2 hx hy ha.le hb.le hab
  simp only [smul_eq_mul, F9] at s2 s4 s6 s8 ⊢
  linarith

/-- `F9` is strictly convex on `[-1, 1]`. -/
theorem strictConvexOn_F9_Icc : StrictConvexOn ℝ (Set.Icc (-1) 1) F9 :=
  strictConvexOn_F9.subset (Set.subset_univ _) (convex_Icc _ _)

/-- `t ↦ h2 ((1 + t) / 2)` is strictly concave on `[-1, 1]`. -/
theorem strictConcaveOn_h2_half :
    StrictConcaveOn ℝ (Set.Icc (-1) 1) (fun t : ℝ => h2 ((1 + t) / 2)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx' : (1 + x) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : (1 + y) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hne : (1 + x) / 2 ≠ (1 + y) / 2 := by intro h; apply hxy; linarith
  have h := Real.strictConcave_binEntropy.2 hx' hy' hne ha hb hab
  simp only [smul_eq_mul, ← h2_eq_binEntropy] at h ⊢
  have he : (1 + (a * x + b * y)) / 2 = a * ((1 + x) / 2) + b * ((1 + y) / 2) := by
    linear_combination (-1 / 2 : ℝ) * hab
  rw [he]
  exact h

/-- Any even strictly convex function on `[-1, 1]` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_of_even_strictConvexOn {Ψ : ℝ → ℝ}
    (heven : ∀ t, Ψ (-t) = Ψ t) (hconv : StrictConvexOn ℝ (Set.Icc (-1) 1) Ψ) :
    StrictMonoOn Ψ (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hbpos : 0 < b := lt_of_le_of_lt ha.1 hab
  have hmem_b : b ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hb.1], hb.2⟩
  have hmem_nb : -b ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hne : b ≠ -b := by intro h; linarith
  set w₁ : ℝ := (b + a) / (2 * b)
  set w₂ : ℝ := (b - a) / (2 * b)
  have hw1 : 0 < w₁ := div_pos (by linarith [ha.1]) (by linarith)
  have hw2 : 0 < w₂ := div_pos (by linarith) (by linarith)
  have hwsum : w₁ + w₂ = 1 := by
    simp only [w₁, w₂]; field_simp; ring
  have hcomb : w₁ • b + w₂ • (-b) = a := by
    simp only [smul_eq_mul, w₁, w₂]; field_simp; ring
  have hlt := hconv.2 hmem_b hmem_nb hne hw1 hw2 hwsum
  rw [hcomb, heven b] at hlt
  simp only [smul_eq_mul] at hlt
  have hrhs : w₁ * Ψ b + w₂ * Ψ b = Ψ b := by rw [← add_mul, hwsum, one_mul]
  linarith

/-- Any even strictly concave function on `[-1, 1]` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_of_even_strictConcaveOn {Ψ : ℝ → ℝ}
    (heven : ∀ t, Ψ (-t) = Ψ t) (hconc : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ) :
    StrictAntiOn Ψ (Set.Icc 0 1) := by
  have hmono := strictMonoOn_of_even_strictConvexOn
    (Ψ := fun t => -Ψ t) (fun t => by rw [heven]) hconc.neg
  intro a ha b hb hab
  have h := hmono ha hb hab
  linarith

theorem strictMonoOn_Sq {q : ℝ} (hq : 1 < q) : StrictMonoOn (Sq q) (Set.Icc 0 1) :=
  strictMonoOn_of_even_strictConvexOn (Sq_neg q) (strictConvexOn_Sq hq)

theorem strictAntiOn_Sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (Sq q) (Set.Icc 0 1) :=
  strictAntiOn_of_even_strictConcaveOn (Sq_neg q) (strictConcaveOn_Sq hq0 hq1)

theorem strictMonoOn_F9_Icc : StrictMonoOn F9 (Set.Icc 0 1) :=
  strictMonoOn_of_even_strictConvexOn F9_neg strictConvexOn_F9_Icc

theorem strictMonoOn_F9_Ici : StrictMonoOn F9 (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold F9
  have h2 : a ^ 2 < b ^ 2 := by nlinarith
  have h4 : a ^ 4 < b ^ 4 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have h6 : a ^ 6 < b ^ 6 := by nlinarith [sq_nonneg (a ^ 2), sq_nonneg (b ^ 2)]
  have h8 : a ^ 8 < b ^ 8 := by nlinarith [sq_nonneg (a ^ 3), sq_nonneg (b ^ 3)]
  linarith

theorem strictAntiOn_h2_half : StrictAntiOn (fun t : ℝ => h2 ((1 + t) / 2)) (Set.Icc 0 1) :=
  strictAntiOn_of_even_strictConcaveOn h2_half_neg strictConcaveOn_h2_half

/-! ## Boundary & Non-Vacuity Sanity Checks (`N = 0`, `N = 1`, `ρ = 0`, `|ρ| = 1`, `parity2`) -/

/-- For every `x`, `∑_y noiseKernel ρ x y = 1`. -/
theorem sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y, noiseKernel ρ x y = 1 :=
  YuHalf.SpecSanity.sum_noiseKernel ρ x

/-- At `ρ = 0`, `noiseOp 0 f x = 0` for any balanced `f`. -/
theorem noiseOp_zero_of_isBalanced {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBalanced f)
    (x : Fin N → Bool) : noiseOp 0 f x = 0 := by
  unfold noiseOp noiseKernel
  have hk : ∀ y : Fin N → Bool,
      (∏ i : Fin N, if x i = y i then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) = (1 / 2) ^ N := by
    intro y
    have : ∀ i : Fin N, (if x i = y i then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) = 1 / 2 := by
      intro i; split_ifs <;> norm_num
    simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [IsBalanced] at hf
  simp_rw [hk, ← Finset.mul_sum, hf, mul_zero]

/-- At `ρ = 1`, `noiseOp 1 f x = f x`. -/
theorem noiseOp_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp 1 f x = f x := by
  unfold noiseOp noiseKernel
  rw [Finset.sum_eq_single x]
  · have hk1 : (∏ i : Fin N, if x i = x i then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 1 := by
      apply Finset.prod_eq_one; intro i _; simp
    rw [hk1, one_mul]
  · intro y _ hyx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hall
      exact hyx (funext fun i => Classical.not_not.mp fun (hni : y i ≠ x i) => hall ⟨i, hni.symm⟩)
    have hk0 : (∏ j : Fin N, if x j = y j then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hk0, zero_mul]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- At `ρ = -1`, `noiseOp (-1) f x = f (fun i => !x i)`. -/
theorem noiseOp_neg_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-1) f x = f (fun i => !x i) := by
  have h := YuHalf.SpecSanity.noiseOp_neg_rho (1 : ℝ) f x
  exact h.trans (noiseOp_one f (fun i => !x i))

/-- Dimension `N = 0`: every balanced function is identically `0` and strictly satisfies all
non-degenerate headlines (`0 < |ρ| ≤ 1`). -/
theorem dim_zero_sanity (f : (Fin 0 → Bool) → ℝ) (hf : IsBalanced f) {ρ : ℝ}
    (hρ0 : 0 < |ρ|) (hρ1 : |ρ| ≤ 1) :
    (∀ x, f x = 0) ∧
    IsBounded f ∧ ¬ IsBoolean f ∧ ¬ IsDictator f ∧
    h2 ((1 + |ρ|) / 2) < expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) ∧
    expect (fun x => F9 (noiseOp ρ f x)) < F9 |ρ| ∧
    (∀ q : ℝ, 0 < q → q < 1 → Sq q |ρ| < expect (fun x => Sq q (noiseOp ρ f x))) ∧
    (∀ q : ℝ, 1 < q → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) := by
  have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
    intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
  have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
    intro x; have h := hf; rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
  have hexp : ∀ Ψ : ℝ → ℝ, expect (fun x => Ψ (noiseOp ρ f x)) = Ψ 0 := by
    intro Ψ
    rw [expect, huniv Fin.elim0, Finset.sum_singleton]
    norm_num [noiseOp, h0]
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmemρ : |ρ| ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ1⟩
  refine ⟨h0, fun x => by rw [h0 x]; norm_num, ?_, fun ⟨i, _⟩ => i.elim0, ?_, ?_, ?_, ?_⟩
  · intro hB; rcases hB Fin.elim0 with h | h <;> rw [h0] at h <;> norm_num at h
  · rw [hexp (fun t => h2 ((1 + t) / 2))]
    exact strictAntiOn_h2_half hmem0 hmemρ hρ0
  · rw [hexp F9]
    exact strictMonoOn_F9_Icc hmem0 hmemρ hρ0
  · intro q hq0 hq1
    rw [hexp (Sq q)]
    exact strictAntiOn_Sq hq0 hq1 hmem0 hmemρ hρ0
  · intro q hq
    rw [hexp (Sq q)]
    exact strictMonoOn_Sq hq hmem0 hmemρ hρ0

/-- Dimension `N = 1`: every balanced Boolean function on `Fin 1 → Bool` is a dictator. -/
theorem dim_one_isDictator_of_balanced_boolean {f : (Fin 1 → Bool) → ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) : IsDictator f := by
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => true, fun _ => false} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hx : x 0 = true
    · left; funext i; fin_cases i; exact hx
    · right; funext i; fin_cases i; exact Bool.eq_false_iff.mpr hx
  have hne : (fun _ : Fin 1 => true) ≠ (fun _ => false) := by
    intro h; have := congrFun h 0; simp at this
  rw [IsBalanced, huniv, Finset.sum_pair hne] at hbal
  refine ⟨0, ?_⟩
  rcases hB (fun _ => true) with ht | ht
  · left
    have hf : f (fun _ => false) = -1 := by linarith
    intro x
    cases hx : x 0
    · have : x = fun _ => false := by funext i; fin_cases i; exact hx
      rw [this, hf]; simp
    · have : x = fun _ => true := by funext i; fin_cases i; exact hx
      rw [this, ht]; simp
  · right
    have hf : f (fun _ => false) = 1 := by linarith
    intro x
    cases hx : x 0
    · have : x = fun _ => false := by funext i; fin_cases i; exact hx
      rw [this, hf]; simp
    · have : x = fun _ => true := by funext i; fin_cases i; exact hx
      rw [this, ht]; simp

/-- Non-vacuity witness on `N = 2`: `parity2 x = x_0 x_1` is balanced, Boolean, not a dictator,
and strictly satisfies all headlines on `0 < |ρ| < 1`. -/
def parity2 (x : Fin 2 → Bool) : ℝ := if x 0 = x 1 then 1 else -1

theorem parity2_sanity :
    IsBalanced parity2 ∧ IsBoolean parity2 ∧ ¬ IsDictator parity2 ∧
    (∀ (ρ : ℝ) (Ψ : ℝ → ℝ), (∀ t, Ψ (-t) = Ψ t) →
      expect (fun x => Ψ (noiseOp ρ parity2 x)) = Ψ (ρ ^ 2)) ∧
    (∀ ρ : ℝ, 0 < |ρ| → |ρ| < 1 →
      h2 ((1 + |ρ|) / 2) < expect (fun x => h2 ((1 + noiseOp ρ parity2 x) / 2)) ∧
      expect (fun x => F9 (noiseOp ρ parity2 x)) < F9 |ρ| ∧
      (∀ q : ℝ, 0 < q → q < 1 → Sq q |ρ| < expect (fun x => Sq q (noiseOp ρ parity2 x))) ∧
      (∀ q : ℝ, 1 < q → expect (fun x => Sq q (noiseOp ρ parity2 x)) < Sq q |ρ|)) := by
  have hp := YuHalf.SpecSanity.deficit_parity2
  have hbal : IsBalanced parity2 := hp.1
  have hB : IsBoolean parity2 := hp.2.1
  have hnd : ¬ IsDictator parity2 := hp.2.2.1
  have huniv2 : (Finset.univ : Finset (Fin 2 → Bool)) =
      {fun _ => true, fun _ => false, fun i => if i = 0 then true else false,
       fun i => if i = 0 then false else true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hx0 : x 0 <;> rcases hx1 : x 1
    · right; left; funext i; fin_cases i <;> assumption
    · right; right; right; funext i; fin_cases i <;> simp [hx0, hx1]
    · right; right; left; funext i; fin_cases i <;> simp [hx0, hx1]
    · left; funext i; fin_cases i <;> assumption
  have hne01 : (fun _ : Fin 2 => true) ≠ (fun _ => false) := fun h => by have := congrFun h 0; simp at this
  have hne02 : (fun _ : Fin 2 => true) ≠ (fun i => if i = 0 then true else false) :=
    fun h => by have := congrFun h 1; simp at this
  have hne03 : (fun _ : Fin 2 => true) ≠ (fun i => if i = 0 then false else true) :=
    fun h => by have := congrFun h 0; simp at this
  have hne12 : (fun _ : Fin 2 => false) ≠ (fun i => if i = 0 then true else false) :=
    fun h => by have := congrFun h 0; simp at this
  have hne13 : (fun _ : Fin 2 => false) ≠ (fun i => if i = 0 then false else true) :=
    fun h => by have := congrFun h 1; simp at this
  have hne23 : (fun i : Fin 2 => if i = 0 then true else false) ≠ (fun i => if i = 0 then false else true) :=
    fun h => by have := congrFun h 0; simp at this
  have hsum4 : ∀ g : (Fin 2 → Bool) → ℝ,
      ∑ x, g x = g (fun _ => true) + g (fun _ => false) +
        g (fun i => if i = 0 then true else false) + g (fun i => if i = 0 then false else true) := by
    intro g
    rw [huniv2,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02, hne03⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hne23),
      Finset.sum_singleton]
    ring
  have hprod2 : ∀ h : Fin 2 → ℝ, ∏ i, h i = h 0 * h 1 := by
    intro h
    have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [hu, Finset.prod_pair (by decide)]
  have hT_par : ∀ (ρ : ℝ) (x : Fin 2 → Bool), noiseOp ρ parity2 x = ρ ^ 2 * parity2 x := by
    intro ρ x
    unfold noiseOp noiseKernel
    rw [hsum4]
    simp only [hprod2, parity2]
    rcases x 0 <;> rcases x 1 <;> simp <;> ring
  have heval : ∀ (ρ : ℝ) (Ψ : ℝ → ℝ), (∀ t, Ψ (-t) = Ψ t) →
      expect (fun x => Ψ (noiseOp ρ parity2 x)) = Ψ (ρ ^ 2) := by
    intro ρ Ψ heven
    unfold expect
    have hpt : ∀ x, Ψ (noiseOp ρ parity2 x) = Ψ (ρ ^ 2) := by
      intro x
      rw [hT_par]
      unfold parity2
      split_ifs
      · simp
      · simp [heven]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    norm_num
  refine ⟨hbal, hB, hnd, heval, ?_⟩
  intro ρ hρ0 hρ1
  have hsq_lt : ρ ^ 2 < |ρ| := by
    rw [← sq_abs]; nlinarith [abs_pos.mp hρ0]
  have hmem_sq : ρ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg ρ, by linarith⟩
  have hmem_abs : |ρ| ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ1.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval ρ (fun t => h2 ((1 + t) / 2)) h2_half_neg]
    exact strictAntiOn_h2_half hmem_sq hmem_abs hsq_lt
  · rw [heval ρ F9 F9_neg]
    exact strictMonoOn_F9_Icc hmem_sq hmem_abs hsq_lt
  · intro q hq0 hq1
    rw [heval ρ (Sq q) (Sq_neg q)]
    exact strictAntiOn_Sq hq0 hq1 hmem_sq hmem_abs hsq_lt
  · intro q hq
    rw [heval ρ (Sq q) (Sq_neg q)]
    exact strictMonoOn_Sq hq hmem_sq hmem_abs hsq_lt

end YuQ9.SpecSanity


