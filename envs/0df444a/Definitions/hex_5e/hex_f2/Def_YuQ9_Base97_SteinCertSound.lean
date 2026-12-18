-- Prove2me | Definitions.hex_5e.hex_f2.Def_YuQ9_Base97_SteinCertSound
-- name    : YuQ9_Base97_SteinCertSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:16:06.756232+00:00
-- url     : https://prove2.me/theorems/5ef20545-0ee3-5439-9a37-a0f4befa9f36
-- title:
--   YuQ9.Base97.SteinCertSound: verbatim lift of upstream YuQ9/Base97/SteinCertSound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Base97/SteinCertSound.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 67 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 553-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_93.hex_d5.Def_QStab_Cert_ClosureSound
import Definitions.hex_8e.hex_c8.Def_YuQ9_Base97_SteinCert
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Real-Number Soundness of the Stein Integral Family and Certified Degree-181 Minorants

This module establishes:

1. `a0 = √(2/π) < 399/500 = kappa`.
2. The Stein integral family `steinI k x = ∫_0^∞ t^k exp(-x t - t² / 2) dt` (`x > -1/4`), its
   recurrence, derivatives, Stein's equation `s'(x) - x s(x) = |x| - a₀`, and the `C²` residual
   `g(x) = s'(x) - |x|` with `g''(x) = -a₀ · steinI 3 |x|`.
3. Odd-order alternating Taylor lower bound `∑_{m=0}^{2M+1} (-1)^m u^m / m! ≤ exp(-u)` (`u ≥ 0`).
4. Soundness of `YuQ9.Base97.SteinCert`:
   - `3 / 8 < steinI 3 1` (`steinI_three_one_gt`),
   - For each of the 5 minorants `m ∈ {minorant0, ..., minorant4}` from `stein_minorants.json`,
     `minorantEval m x ≤ steinI 3 x` for **all** `x ≥ 0` (`minorant_le_steinI3`).
-/

namespace YuQ9.Base97.Stein

open Finset MeasureTheory QStab.Sec9.CB2 YuQ9.Base97.SteinCert

/-! ## Part 1: Rational Constant `a₀ = √(2/π) < 399/500 = κ` -/

/-- `a₀ = √(2 / π)`. -/
noncomputable def a0 : ℝ := Real.sqrt (2 / Real.pi)

/-- `κ = 399 / 500`. -/
noncomputable def kappa : ℝ := 399 / 500

lemma a0_pos : 0 < a0 := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)

/-- `a₀ = √(2/π) < 399/500 = κ` (since `π > 3.1415` implies `κ² π > 2`). -/
theorem a0_lt_kappa : a0 < kappa := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  unfold a0 kappa
  rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
  nlinarith

lemma a0_le_kappa : a0 ≤ kappa := a0_lt_kappa.le

lemma a0_mul_sqrt_pi_div_two : a0 * Real.sqrt (Real.pi / 2) = 1 := by
  unfold a0
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi),
    show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]

/-! ## Part 2: Stein Integral Family `steinI k x` and Stein's `C²` Equation -/

/-- `steinI k x = ∫_0^∞ t^k exp(-x t - t² / 2) dt`. -/
noncomputable def steinI (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-x * t - t ^ 2 / 2)

/-- Dominating bound: for `t ≥ 0` and `x ≥ -1/4`,
`t^k exp(-x t - t²/2) ≤ (4^k k! exp 1) exp(-t/2)`. -/
lemma steinI_dom_bound (k : ℕ) {x t : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) (ht : 0 ≤ t) :
    t ^ k * Real.exp (-x * t - t ^ 2 / 2) ≤
      (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * t) := by
  have hpow : (t / 4) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (t / 4) :=
    Real.pow_div_factorial_le_exp (t / 4) (by linarith) k
  have htk : t ^ k ≤ 4 ^ k * (Nat.factorial k : ℝ) * Real.exp (t / 4) := by
    have h1 : (t / 4) ^ k ≤ Real.exp (t / 4) * (Nat.factorial k : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos k))).mp hpow
    rw [div_pow] at h1
    have h2 : t ^ k ≤ Real.exp (t / 4) * (Nat.factorial k : ℝ) * 4 ^ k :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)).mp h1
    linarith
  have hexp_le : Real.exp (t / 4) * Real.exp (-x * t - t ^ 2 / 2) ≤
      Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (t - 1) ^ 2 / 2 := by positivity
    nlinarith
  calc t ^ k * Real.exp (-x * t - t ^ 2 / 2)
      ≤ (4 ^ k * (Nat.factorial k : ℝ) * Real.exp (t / 4)) * Real.exp (-x * t - t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right htk (Real.exp_nonneg _)
    _ = 4 ^ k * (Nat.factorial k : ℝ) * (Real.exp (t / 4) * Real.exp (-x * t - t ^ 2 / 2)) := by ring
    _ ≤ 4 ^ k * (Nat.factorial k : ℝ) * (Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * t) := by ring

lemma integrableOn_steinI (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-x * t - t ^ 2 / 2)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) *
      Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 k) (Real.exp_nonneg _))]
    exact steinI_dom_bound k hx ht0

lemma steinI_nonneg (k : ℕ) (x : ℝ) : 0 ≤ steinI k x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    mul_nonneg (pow_nonneg (le_of_lt ht) k) (Real.exp_nonneg _)

/-- `steinI 0 0 = √(π / 2)`. -/
lemma steinI_zero_zero : steinI 0 0 = Real.sqrt (Real.pi / 2) := by
  unfold steinI
  have hrew : (fun t : ℝ => t ^ 0 * Real.exp (-(0 : ℝ) * t - t ^ 2 / 2)) =
      fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    funext t; simp [div_eq_mul_inv]; ring_nf
  rw [hrew, integral_gaussian_Ioi (1 / 2 : ℝ)]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
    show Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
      congr 1; ring]

/-- Tendsto zero at `+∞` for `t^k exp(-x t - t²/2)` when `x ≥ -1/4`. -/
lemma tendsto_steinI_integrand (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    Filter.Tendsto (fun t : ℝ => t ^ k * Real.exp (-x * t - t ^ 2 / 2)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun t ht =>
      mul_nonneg (pow_nonneg ht k) (Real.exp_nonneg _)⟩)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht => steinI_dom_bound k hx ht⟩) ?_
  have h0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id)
  simpa using h0.const_mul (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1)

/-- IBP recurrence: `steinI 1 x = 1 - x * steinI 0 x` for `x ≥ -1/4`. -/
lemma steinI_one_eq {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    steinI 1 x = 1 - x * steinI 0 x := by
  let F : ℝ → ℝ := fun t => Real.exp (-x * t - t ^ 2 / 2)
  let F' : ℝ → ℝ := fun t => (-x * (t ^ 0 * Real.exp (-x * t - t ^ 2 / 2))) -
      (t ^ 1 * Real.exp (-x * t - t ^ 2 / 2))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -x * u - u ^ 2 / 2) (-x - t) t := by
      have ha : HasDerivAt (fun u : ℝ => -x * u) (-x) t := by
        simpa using (hasDerivAt_id' t).const_mul (-x)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        refine (((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_; ring
      exact ha.sub hb
    refine (h1.exp).congr_deriv ?_
    dsimp [F']; ring
  have hint : IntegrableOn F' (Set.Ioi 0) :=
    ((integrableOn_steinI 0 hx).const_mul (-x)).sub (integrableOn_steinI 1 hx)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    simpa [F] using tendsto_steinI_integrand 0 hx
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := F') (a := 0) (m := 0)
    (hderiv 0 (Set.mem_Ici.mpr (le_refl 0))).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (Set.mem_Ici.mpr (le_of_lt ht))) hint htend
  have hF0 : F 0 = 1 := by simp [F]
  rw [hF0, zero_sub] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t = -x * steinI 0 x - steinI 1 x := by
    dsimp [F', steinI]
    rw [integral_sub ((integrableOn_steinI 0 hx).const_mul (-x)) (integrableOn_steinI 1 hx),
      integral_const_mul]
  linarith

/-- IBP recurrence: `steinI (k + 2) x = (k + 1) * steinI k x - x * steinI (k + 1) x` for `x ≥ -1/4`. -/
lemma steinI_add_two_eq (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    steinI (k + 2) x = ((k + 1 : ℕ) : ℝ) * steinI k x - x * steinI (k + 1) x := by
  let F : ℝ → ℝ := fun t => t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2)
  let F' : ℝ → ℝ := fun t =>
    (((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2)) -
      x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) -
    t ^ (k + 2) * Real.exp (-x * t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t _
    have hpow : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-x * u - u ^ 2 / 2))
        (Real.exp (-x * t - t ^ 2 / 2) * (-x - t)) t := by
      have ha : HasDerivAt (fun u : ℝ => -x * u) (-x) t := by
        simpa using (hasDerivAt_id' t).const_mul (-x)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        refine (((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_; ring
      exact (ha.sub hb).exp
    refine (hpow.mul hexp).congr_deriv ?_
    dsimp [F']; rw [pow_succ _ (k + 1)]; ring
  have hint : IntegrableOn F' (Set.Ioi 0) :=
    (((integrableOn_steinI k hx).const_mul ((k + 1 : ℕ) : ℝ)).sub
      ((integrableOn_steinI (k + 1) hx).const_mul x)).sub (integrableOn_steinI (k + 2) hx)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := tendsto_steinI_integrand (k + 1) hx
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := F') (a := 0) (m := 0)
    (hderiv 0 (Set.mem_Ici.mpr (le_refl 0))).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (Set.mem_Ici.mpr (le_of_lt ht))) hint htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t =
      ((k + 1 : ℕ) : ℝ) * steinI k x - x * steinI (k + 1) x - steinI (k + 2) x := by
    have h1 : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) :=
      (integrableOn_steinI k hx).const_mul _
    have h2 : IntegrableOn (fun t : ℝ => x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) :=
      (integrableOn_steinI (k + 1) hx).const_mul _
    have h12 : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2)) -
        x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) := h1.sub h2
    dsimp [F', steinI]
    rw [integral_sub h12 (integrableOn_steinI (k + 2) hx), integral_sub h1 h2,
      integral_const_mul, integral_const_mul]
  linarith

lemma steinI_one_zero : steinI 1 0 = 1 := by
  have := steinI_one_eq (x := 0) (by norm_num); linarith

lemma steinI_two_zero : steinI 2 0 = Real.sqrt (Real.pi / 2) := by
  have h := steinI_add_two_eq 0 (x := 0) (by norm_num)
  rw [steinI_zero_zero] at h
  simp only [zero_add, Nat.cast_one, one_mul, zero_mul, sub_zero] at h
  exact h

/-- Differentiation under the integral sign: `(steinI k)'(x) = -steinI (k + 1) x` for `x > -1/8`. -/
lemma hasDerivAt_steinI (k : ℕ) {x : ℝ} (hx : -(1 / 8 : ℝ) < x) :
    HasDerivAt (steinI k) (-steinI (k + 1) x) x := by
  let F : ℝ → ℝ → ℝ := fun y t => t ^ k * Real.exp (-y * t - t ^ 2 / 2)
  let F' : ℝ → ℝ → ℝ := fun y t => -(t ^ (k + 1) * Real.exp (-y * t - t ^ 2 / 2))
  let bound : ℝ → ℝ := fun t => (4 ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) * Real.exp 1) *
      Real.exp (-(1 / 2 : ℝ) * t)
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hball_ge : ∀ y ∈ Metric.ball x (1 / 8), -(1 / 4 : ℝ) ≤ y := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := F) (F' := F') (x₀ := x) (s := Metric.ball x (1 / 8)) (bound := bound)
    (Metric.ball_mem_nhds x hε)
    (Filter.Eventually.of_forall fun y =>
      ((continuous_pow k).mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).aestronglyMeasurable)
    (integrableOn_steinI k (by linarith))
    (((continuous_pow (k + 1)).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      have ht0 : 0 ≤ t := le_of_lt ht
      dsimp [F', bound]
      rw [abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg ht0 (k + 1)) (Real.exp_nonneg _))]
      exact steinI_dom_bound (k + 1) (hball_ge y hy) ht0)
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _)
    (Filter.Eventually.of_forall fun t y _ => by
      dsimp [F, F']
      have hlin : HasDerivAt (fun u : ℝ => -u * t - t ^ 2 / 2) (-t) y := by
        refine (((hasDerivAt_id' y).neg.mul_const t).sub_const (t ^ 2 / 2)).congr_deriv ?_; ring
      refine ((hlin.exp).const_mul (t ^ k)).congr_deriv ?_
      rw [pow_succ]; ring)
  have heq : ∫ t in Set.Ioi (0 : ℝ), F' x t = -steinI (k + 1) x := by
    dsimp [F', steinI]; exact integral_neg _
  rw [heq] at h
  exact h.2

/-- Stein solution `s(x)` (odd on `ℝ`), `s'(x)`, `g(x) = s'(x) - |x|` (even, `C²`), `g'(x)`, `g''(x)`. -/
noncomputable def steinS (x : ℝ) : ℝ :=
  if 0 ≤ x then a0 * steinI 0 x - 1 else -(a0 * steinI 0 (-x) - 1)

noncomputable def steinS' (x : ℝ) : ℝ := -a0 * steinI 1 |x|

noncomputable def steinG (x : ℝ) : ℝ := -a0 * steinI 1 |x| - |x|

noncomputable def steinG' (x : ℝ) : ℝ :=
  if 0 ≤ x then a0 * steinI 2 x - 1 else -(a0 * steinI 2 (-x) - 1)

noncomputable def steinG'' (x : ℝ) : ℝ := -a0 * steinI 3 |x|

lemma steinS_zero : steinS 0 = 0 := by
  simp only [steinS, le_refl, ↓reduceIte, steinI_zero_zero, a0_mul_sqrt_pi_div_two, sub_self]

lemma steinG'_zero : steinG' 0 = 0 := by
  simp only [steinG', le_refl, ↓reduceIte, steinI_two_zero, a0_mul_sqrt_pi_div_two, sub_self]

lemma steinS_neg (x : ℝ) : steinS (-x) = -steinS x := by
  unfold steinS
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [if_pos (by linarith), if_neg (by linarith), neg_neg]
  · simp only [neg_zero, le_refl, ↓reduceIte, steinI_zero_zero, a0_mul_sqrt_pi_div_two, sub_self, neg_zero]
  · rw [if_neg (by linarith), if_pos hx.le, neg_neg]

lemma steinG_neg (x : ℝ) : steinG (-x) = steinG x := by simp [steinG]

lemma steinS'_eq (x : ℝ) : steinS' x = |x| + steinG x := by unfold steinS' steinG; ring

/-- Stein's equation everywhere on `ℝ`: `s'(x) - x s(x) = |x| - a₀`. -/
theorem stein_eq (x : ℝ) : steinS' x - x * steinS x = |x| - a0 := by
  unfold steinS' steinS
  split_ifs with hx
  · rw [abs_of_nonneg hx, steinI_one_eq (by linarith)]; ring
  · push Not at hx
    rw [abs_of_neg hx, steinI_one_eq (by linarith)]; ring

/-- Helper: glue left and right derivatives at `0`. -/
lemma hasDerivAt_zero_of_Iic_Ici {f : ℝ → ℝ} {d : ℝ}
    (hL : HasDerivWithinAt f d (Set.Iic 0) 0) (hR : HasDerivWithinAt f d (Set.Ici 0) 0) :
    HasDerivAt f d 0 := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hL.union hR

theorem hasDerivAt_steinS (x : ℝ) : HasDerivAt steinS (steinS' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinS =ᶠ[nhds x] fun y => -(a0 * steinI 0 (-y) - 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [steinS, not_le.mpr (Set.mem_Iio.mp hy)]
    have hd : HasDerivAt (fun y => -(a0 * steinI 0 (-y) - 1)) (-a0 * steinI 1 (-x)) x := by
      have h1 : HasDerivAt (fun y => steinI 0 (-y)) (-steinI 1 (-x) * (-1)) x :=
        (hasDerivAt_steinI 0 (by linarith)).comp x (hasDerivAt_neg x)
      refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
    rw [steinS', abs_of_neg hx]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinS (fun y => -(a0 * steinI 0 (-y) - 1)) (Set.Iic 0) := by
        intro y hy
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
        · dsimp only; rw [steinS_zero, neg_zero, steinI_zero_zero, a0_mul_sqrt_pi_div_two]; ring
        · simp [steinS, not_le.mpr hlt]
      have hd : HasDerivAt (fun y => -(a0 * steinI 0 (-y) - 1)) (-a0 * steinI 1 0) 0 := by
        have h1 : HasDerivAt (fun y => steinI 0 (-y)) (-steinI 1 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 0 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
      rw [steinS', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinS (fun y => a0 * steinI 0 y - 1) (Set.Ici 0) :=
        fun y hy => by simp [steinS, Set.mem_Ici.mp hy]
      have hd : HasDerivAt (fun y => a0 * steinI 0 y - 1) (-a0 * steinI 1 0) 0 := by
        refine (((hasDerivAt_steinI 0 (by norm_num)).const_mul a0).sub_const 1).congr_deriv ?_; ring
      rw [steinS', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinS =ᶠ[nhds x] fun y => a0 * steinI 0 y - 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [steinS, le_of_lt (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => a0 * steinI 0 y - 1) (-a0 * steinI 1 x) x := by
      refine (((hasDerivAt_steinI 0 (by linarith)).const_mul a0).sub_const 1).congr_deriv ?_; ring
    rw [steinS', abs_of_pos hx]
    exact hd.congr_of_eventuallyEq hev

theorem hasDerivAt_steinG (x : ℝ) : HasDerivAt steinG (steinG' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinG =ᶠ[nhds x] fun y => -a0 * steinI 1 (-y) + y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [steinG, abs_of_neg (Set.mem_Iio.mp hy)]; ring
    have hd : HasDerivAt (fun y => -a0 * steinI 1 (-y) + y) (-(a0 * steinI 2 (-x) - 1)) x := by
      have h1 : HasDerivAt (fun y => steinI 1 (-y)) (-steinI 2 (-x) * (-1)) x :=
        (hasDerivAt_steinI 1 (by linarith)).comp x (hasDerivAt_neg x)
      refine ((h1.const_mul (-a0)).add (hasDerivAt_id' x)).congr_deriv ?_; ring
    rw [steinG', if_neg (not_le.mpr hx)]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinG (fun y => -a0 * steinI 1 (-y) + y) (Set.Iic 0) :=
        fun y hy => by simp only [steinG, abs_of_nonpos (Set.mem_Iic.mp hy)]; ring
      have hd : HasDerivAt (fun y => -a0 * steinI 1 (-y) + y) 0 0 := by
        have h1 : HasDerivAt (fun y => steinI 1 (-y)) (-steinI 2 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 1 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine ((h1.const_mul (-a0)).add (hasDerivAt_id' 0)).congr_deriv ?_
        rw [steinI_two_zero]; linarith [a0_mul_sqrt_pi_div_two]
      rw [steinG'_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinG (fun y => -a0 * steinI 1 y - y) (Set.Ici 0) :=
        fun y hy => by simp only [steinG, abs_of_nonneg (Set.mem_Ici.mp hy)]
      have hd : HasDerivAt (fun y => -a0 * steinI 1 y - y) 0 0 := by
        refine (((hasDerivAt_steinI 1 (by norm_num)).const_mul (-a0)).sub (hasDerivAt_id' 0)).congr_deriv ?_
        rw [steinI_two_zero]; linarith [a0_mul_sqrt_pi_div_two]
      rw [steinG'_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinG =ᶠ[nhds x] fun y => -a0 * steinI 1 y - y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp only [steinG, abs_of_pos (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => -a0 * steinI 1 y - y) (a0 * steinI 2 x - 1) x := by
      refine (((hasDerivAt_steinI 1 (by linarith)).const_mul (-a0)).sub (hasDerivAt_id' x)).congr_deriv ?_; ring
    rw [steinG', if_pos hx.le]
    exact hd.congr_of_eventuallyEq hev

theorem hasDerivAt_steinG' (x : ℝ) : HasDerivAt steinG' (steinG'' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinG' =ᶠ[nhds x] fun y => -(a0 * steinI 2 (-y) - 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [steinG', not_le.mpr (Set.mem_Iio.mp hy)]
    have hd : HasDerivAt (fun y => -(a0 * steinI 2 (-y) - 1)) (-a0 * steinI 3 (-x)) x := by
      have h1 : HasDerivAt (fun y => steinI 2 (-y)) (-steinI 3 (-x) * (-1)) x :=
        (hasDerivAt_steinI 2 (by linarith)).comp x (hasDerivAt_neg x)
      refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
    rw [steinG'', abs_of_neg hx]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinG' (fun y => -(a0 * steinI 2 (-y) - 1)) (Set.Iic 0) := by
        intro y hy
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
        · dsimp only; rw [steinG'_zero, neg_zero, steinI_two_zero, a0_mul_sqrt_pi_div_two]; ring
        · simp [steinG', not_le.mpr hlt]
      have hd : HasDerivAt (fun y => -(a0 * steinI 2 (-y) - 1)) (-a0 * steinI 3 0) 0 := by
        have h1 : HasDerivAt (fun y => steinI 2 (-y)) (-steinI 3 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 2 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
      rw [steinG'', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinG' (fun y => a0 * steinI 2 y - 1) (Set.Ici 0) :=
        fun y hy => by simp [steinG', Set.mem_Ici.mp hy]
      have hd : HasDerivAt (fun y => a0 * steinI 2 y - 1) (-a0 * steinI 3 0) 0 := by
        refine (((hasDerivAt_steinI 2 (by norm_num)).const_mul a0).sub_const 1).congr_deriv ?_; ring
      rw [steinG'', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinG' =ᶠ[nhds x] fun y => a0 * steinI 2 y - 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [steinG', le_of_lt (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => a0 * steinI 2 y - 1) (-a0 * steinI 3 x) x := by
      refine (((hasDerivAt_steinI 2 (by linarith)).const_mul a0).sub_const 1).congr_deriv ?_; ring
    rw [steinG'', abs_of_pos hx]
    exact hd.congr_of_eventuallyEq hev

/-! ## Part 3: Odd Alternating Taylor Lower Bound & Degree-181 Integral Comparison -/

/-- For any `N : ℕ` and `u ≥ 0`, the alternating Taylor remainder of `exp(-u)` satisfies:
even partial sums `≥ exp(-u)` and odd partial sums `≤ exp(-u)`. -/
lemma exp_neg_taylor_bounds : ∀ (M : ℕ) {u : ℝ}, 0 ≤ u →
    (∑ m ∈ range (2 * M + 1), (-1 : ℝ) ^ m * u ^ m / (Nat.factorial m : ℝ) ≥ Real.exp (-u)) ∧
    (∑ m ∈ range (2 * M + 2), (-1 : ℝ) ^ m * u ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (-u)) := by
  intro M
  induction M with
  | zero =>
    intro u hu
    constructor
    · simp only [mul_zero, zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_one, ge_iff_le]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · simp only [mul_zero, zero_add, Finset.sum_range_succ, pow_zero,
        pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one, neg_mul,
        one_mul]
      linarith [Real.add_one_le_exp (-u)]
  | succ M ih =>
    have hstep_deriv : ∀ (n : ℕ) (x : ℝ),
        HasDerivAt (fun t => Real.exp (-t) - ∑ m ∈ range (n + 2), (-1 : ℝ) ^ m * t ^ m / (Nat.factorial m : ℝ))
          (-(Real.exp (-x) - ∑ m ∈ range (n + 1), (-1 : ℝ) ^ m * x ^ m / (Nat.factorial m : ℝ))) x := by
      intro n x
      have he : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have hs : HasDerivAt (fun t => ∑ m ∈ range (n + 2), (-1 : ℝ) ^ m * t ^ m / (Nat.factorial m : ℝ))
          (∑ m ∈ range (n + 1), (-1 : ℝ) ^ (m + 1) * x ^ m / (Nat.factorial m : ℝ)) x := by
        have hsum := HasDerivAt.fun_sum (u := range (n + 2))
          (A := fun m t => (-1 : ℝ) ^ m * t ^ m / (Nat.factorial m : ℝ))
          (A' := fun m => if m = 0 then 0 else (-1 : ℝ) ^ m * x ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))
          (x := x) fun m _ => by
            rcases m with _ | m
            · simpa using hasDerivAt_const x (1 : ℝ)
            · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              refine ((((hasDerivAt_pow (m + 1) x).const_mul ((-1 : ℝ) ^ (m + 1))).div_const
                (Nat.factorial (m + 1) : ℝ))).congr_deriv ?_
              rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
              have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
              field_simp [hne]
        refine hsum.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp
      refine (he.sub hs).congr_deriv ?_
      have hneg : ∑ m ∈ range (n + 1), (-1 : ℝ) ^ (m + 1) * x ^ m / (Nat.factorial m : ℝ) =
          -(∑ m ∈ range (n + 1), (-1 : ℝ) ^ m * x ^ m / (Nat.factorial m : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
      linarith
    have heven : ∀ u ≥ 0,
        Real.exp (-u) ≤ ∑ m ∈ range (2 * (M + 1) + 1), (-1 : ℝ) ^ m * u ^ m / (Nat.factorial m : ℝ) := by
      intro u hu
      let g : ℝ → ℝ := fun t => Real.exp (-t) - ∑ m ∈ range (2 * M + 3), (-1 : ℝ) ^ m * t ^ m / (Nat.factorial m : ℝ)
      have hanti : AntitoneOn g (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr fun t => (hstep_deriv (2 * M + 1) t).continuousAt).continuousOn
        · exact fun t _ => (hstep_deriv (2 * M + 1) t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hstep_deriv (2 * M + 1) t).deriv]
          have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          linarith [(ih ht0).2]
      have h := hanti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
      have hg0 : g 0 = 0 := by
        dsimp [g]; rw [neg_zero, Real.exp_zero, Finset.sum_range_succ']
        simp [Finset.sum_eq_zero]
      rw [hg0] at h
      have hidx : 2 * (M + 1) + 1 = 2 * M + 3 := by omega
      rw [hidx]; dsimp [g] at h; linarith
    intro u hu
    refine ⟨heven u hu, ?_⟩
    let h : ℝ → ℝ := fun t => Real.exp (-t) - ∑ m ∈ range (2 * M + 4), (-1 : ℝ) ^ m * t ^ m / (Nat.factorial m : ℝ)
    have hmono : MonotoneOn h (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun t => (hstep_deriv (2 * M + 2) t).continuousAt).continuousOn
      · exact fun t _ => (hstep_deriv (2 * M + 2) t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hstep_deriv (2 * M + 2) t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        have hidx : 2 * M + 2 + 1 = 2 * (M + 1) + 1 := by omega
        rw [hidx]
        linarith [heven t ht0]
    have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
    have hh0 : h 0 = 0 := by
      dsimp [h]; rw [neg_zero, Real.exp_zero, Finset.sum_range_succ']
      simp [Finset.sum_eq_zero]
    rw [hh0] at hle
    have hidx : 2 * (M + 1) + 2 = 2 * M + 4 := by omega
    rw [hidx]; dsimp [h] at hle; linarith

/-- Exact degree-181 coefficient `co l = ∑_{k=0}^{181-l} (-1)^{l+k} 5^{l+2k+4} / (l! k! 2^k (l+2k+4))`. -/
noncomputable def co181 (l : ℕ) : ℝ :=
  ∑ k ∈ range (182 - l),
    (-1 : ℝ) ^ (l + k) * (5 : ℝ) ^ (l + 2 * k + 4) /
      ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ))

lemma poly_tay_expand (N : ℕ) (x t : ℝ) :
    t ^ 3 * ∑ m ∈ range N, (-1 : ℝ) ^ m * (x * t + t ^ 2 / 2) ^ m / (Nat.factorial m : ℝ) =
      ∑ m ∈ range N, ∑ l ∈ range (m + 1),
        ((-1 : ℝ) ^ m * x ^ l /
          ((Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ) * (2 : ℝ) ^ (m - l))) *
          t ^ (l + 2 * (m - l) + 3) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [add_pow, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hch : (m.choose l : ℝ) / (Nat.factorial m : ℝ) =
      1 / ((Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hlm
    have hreal : (m.choose l : ℝ) * (Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ) =
        (Nat.factorial m : ℝ) := by exact_mod_cast hnat
    have hne1 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hne2 : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hne3 : (Nat.factorial (m - l) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_div_iff hne1 (mul_ne_zero hne2 hne3)]
    linarith
  rw [mul_pow, div_pow, ← pow_mul]
  have hpowt : t ^ 3 * (t ^ l * t ^ (2 * (m - l))) = t ^ (l + 2 * (m - l) + 3) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc t ^ 3 * ((-1 : ℝ) ^ m * (x ^ l * t ^ l * (t ^ (2 * (m - l)) / 2 ^ (m - l)) *
          (m.choose l : ℝ)) / (Nat.factorial m : ℝ))
      = ((-1 : ℝ) ^ m * x ^ l / 2 ^ (m - l)) * ((m.choose l : ℝ) / (Nat.factorial m : ℝ)) *
          (t ^ 3 * (t ^ l * t ^ (2 * (m - l)))) := by ring
    _ = ((-1 : ℝ) ^ m * x ^ l / 2 ^ (m - l)) *
          (1 / ((Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ))) *
          t ^ (l + 2 * (m - l) + 3) := by rw [hch, hpowt]
    _ = _ := by ring

lemma poly_integral_eq (N : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..5,
        (t ^ 3 * ∑ m ∈ range N, (-1 : ℝ) ^ m * (x * t + t ^ 2 / 2) ^ m / (Nat.factorial m : ℝ)) =
      ∑ l ∈ range N,
        (∑ k ∈ range (N - l),
          (-1 : ℝ) ^ (l + k) * (5 : ℝ) ^ (l + 2 * k + 4) /
            ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ))) *
          x ^ l := by
  simp_rw [poly_tay_expand N x]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro m _
    exact (continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_pow _)).intervalIntegrable 0 5
  have hinner : ∀ m ∈ range N,
      ∫ t in (0 : ℝ)..5, ∑ l ∈ range (m + 1),
        ((-1 : ℝ) ^ m * x ^ l /
          ((Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ) * (2 : ℝ) ^ (m - l))) *
          t ^ (l + 2 * (m - l) + 3) =
      ∑ l ∈ range (m + 1),
        ((-1 : ℝ) ^ m * (5 : ℝ) ^ (l + 2 * (m - l) + 4) /
          ((Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ) * (2 : ℝ) ^ (m - l) *
            ((l + 2 * (m - l) + 4 : ℕ) : ℝ))) * x ^ l := by
    intro m _
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro l _
      exact (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 5
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0 : ℝ) ^ (l + 2 * (m - l) + 3 + 1) = 0 := zero_pow (by omega)
    rw [h0, sub_zero, ← Nat.cast_add_one,
      show l + 2 * (m - l) + 3 + 1 = l + 2 * (m - l) + 4 by omega]
    ring
  rw [Finset.sum_congr rfl hinner]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, l⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro ⟨m₁, l₁⟩ hp₁ ⟨m₂, l₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have hl : l₁ = l₂ := congrArg Sigma.fst heq
    subst hl
    have hk : m₁ - l₁ = m₂ - l₁ := by simpa using congrArg Sigma.snd heq
    have hm : m₁ = m₂ := by omega
    subst hm; rfl
  · intro ⟨l, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨l + k, l⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · ext <;> simp
  · intro ⟨m, l⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hlm : l + (m - l) = m := by omega
    rw [hlm]

/-- The degree-181 Taylor lower polynomial lies below `steinI 3 x` for all `x ≥ 0`. -/
theorem poly181_le_steinI3 {x : ℝ} (hx : 0 ≤ x) :
    ∑ l ∈ range 182, co181 l * x ^ l ≤ steinI 3 x := by
  have htrunc : ∫ t in (0 : ℝ)..5, t ^ 3 * Real.exp (-x * t - t ^ 2 / 2) ≤ steinI 3 x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5)]
    unfold steinI
    exact setIntegral_mono_set (integrableOn_steinI 3 (by linarith))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (pow_nonneg (le_of_lt ht) 3) (Real.exp_nonneg _))
      (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
  let tay : ℝ → ℝ := fun t => t ^ 3 *
      ∑ m ∈ range 182, (-1 : ℝ) ^ m * (x * t + t ^ 2 / 2) ^ m / (Nat.factorial m : ℝ)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 5, tay t ≤ t ^ 3 * Real.exp (-x * t - t ^ 2 / 2) := by
    intro t ht
    have hu : 0 ≤ x * t + t ^ 2 / 2 := by nlinarith [ht.1]
    have h1 := (exp_neg_taylor_bounds 90 hu).2
    have heq : -(x * t + t ^ 2 / 2) = -x * t - t ^ 2 / 2 := by ring
    rw [heq] at h1
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg ht.1 3)
  have hint_tay : IntervalIntegrable tay volume 0 5 := by
    apply Continuous.intervalIntegrable
    exact (continuous_pow 3).mul (continuous_finsetSum _ fun m _ =>
      (continuous_const.mul (((continuous_const.mul continuous_id).add
        ((continuous_pow 2).div_const 2)).pow m)).div_const _)
  have hint_rhs : IntervalIntegrable (fun t : ℝ => t ^ 3 * Real.exp (-x * t - t ^ 2 / 2)) volume 0 5 :=
    ((continuous_pow 3).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).intervalIntegrable 0 5
  have hint_le : ∫ t in (0 : ℝ)..5, tay t ≤ ∫ t in (0 : ℝ)..5, t ^ 3 * Real.exp (-x * t - t ^ 2 / 2) :=
    intervalIntegral.integral_mono_on (by norm_num) hint_tay hint_rhs hpt
  have heval : ∫ t in (0 : ℝ)..5, tay t = ∑ l ∈ range 182, co181 l * x ^ l := poly_integral_eq 182 x
  linarith

/-! ## Part 4: Real-Number Soundness of `SteinCert` (`hLo`, `h(1) > 3/8`, and 5 Minorants) -/

lemma fact_eq_factorial : ∀ n : ℕ, SteinCert.fact n = Nat.factorial n
  | 0 => rfl
  | n + 1 => by simp only [SteinCert.fact, Nat.factorial_succ, fact_eq_factorial n]; rfl

lemma dvd_lcmUpTo : ∀ {n d : ℕ}, 1 ≤ d → d ≤ n → d ∣ SteinCert.lcmUpTo n
  | 0, _, h1, h2 => by omega
  | n + 1, d, h1, h2 => by
    simp only [SteinCert.lcmUpTo]
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (dvd_lcmUpTo h1 (Nat.lt_succ_iff.mp hlt)) (Nat.dvd_lcm_left _ _)

lemma lcmUpTo_pos : ∀ n : ℕ, 0 < SteinCert.lcmUpTo n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.lcm_pos (lcmUpTo_pos n) (Nat.succ_pos n)

lemma L366_pos : 0 < SteinCert.L366 := by rw [← L366_eq]; exact lcmUpTo_pos 366
lemma F181_pos : 0 < SteinCert.F181 := by rw [← F181_eq, fact_eq_factorial]; exact Nat.factorial_pos 181
lemma D0_pos : 0 < SteinCert.D0 := by
  rw [← D0_eq]; exact Nat.mul_pos (Nat.mul_pos L366_pos F181_pos) (Nat.pow_pos (by norm_num))

lemma Int_sub_eq (a b : ℤ) : Int.sub a b = a - b := rfl
lemma Nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma Nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma Nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

lemma D0_cast_real : (SteinCert.D0 : ℝ) = (SteinCert.L366 : ℝ) * (SteinCert.F181 : ℝ) * (2 : ℝ) ^ 181 := by
  have h := congrArg (Nat.cast (R := ℝ)) SteinCert.D0_eq.symm
  simpa only [Nat_mul_eq, Nat_pow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

lemma nat_beq_mod2_iff (n : ℕ) : (Nat.beq (Nat.mod n 2) 0 = true) ↔ Even n := by
  change (Nat.beq (n % 2) 0 = true) ↔ Even n
  rw [Nat.beq_eq, Nat.even_iff]

/-- Real-number value of `innerSumNat l m q p2 pos neg`:
`(res.1 - res.2) / D0 = (pos - neg) / D0 + ∑_{k ≤ m} (-1)^{l+k} 25^k / (l! k! 2^k (l + 2k + 4))`. -/
lemma innerSumNat_spec (l : ℕ) : ∀ (m q p2 pos neg : ℕ),
    l + m ≤ 181 →
    q * (Nat.factorial l * Nat.factorial m) = SteinCert.F181 →
    p2 * 2 ^ m = 2 ^ 181 →
    (((SteinCert.innerSumNat l m q p2 pos neg).1 : ℝ) -
     ((SteinCert.innerSumNat l m q p2 pos neg).2 : ℝ)) / (SteinCert.D0 : ℝ) =
      ((pos : ℝ) - (neg : ℝ)) / (SteinCert.D0 : ℝ) +
      ∑ k ∈ range (m + 1),
        (-1 : ℝ) ^ (l + k) * (25 : ℝ) ^ k /
          ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro q p2 pos neg hlm hq hp2
    have hd_dvd : (l + 4) ∣ SteinCert.L366 := by
      rw [← L366_eq]; exact dvd_lcmUpTo (by omega) (by omega)
    have hdiv_L : ((SteinCert.L366 / (l + 4) : ℕ) : ℝ) * ((l + 4 : ℕ) : ℝ) = (SteinCert.L366 : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.div_mul_cancel hd_dvd)
      simpa only [Nat.cast_mul] using h
    have hq_real : (q : ℝ) * (Nat.factorial l : ℝ) = (SteinCert.F181 : ℝ) := by
      have hq' : q * Nat.factorial l = SteinCert.F181 := by simpa using hq
      have h := congrArg (Nat.cast (R := ℝ)) hq'
      simpa only [Nat.cast_mul] using h
    have hp2_real : (p2 : ℝ) = (2 : ℝ) ^ 181 := by
      have hp2' : p2 = 2 ^ 181 := by simpa using hp2
      have h := congrArg (Nat.cast (R := ℝ)) hp2'
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    have hval_div : ((((SteinCert.L366 / (l + 4)) * q * p2 : ℕ) : ℝ)) / (SteinCert.D0 : ℝ) =
        1 / ((Nat.factorial l : ℝ) * ((l + 4 : ℕ) : ℝ)) := by
      have hD0ne : (SteinCert.D0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D0_pos.ne'
      have hfl : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have hl4 : ((l + 4 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_eq_div_iff hD0ne (mul_ne_zero hfl hl4), D0_cast_real, Nat.cast_mul, Nat.cast_mul, hp2_real]
      calc ((SteinCert.L366 / (l + 4) : ℕ) : ℝ) * (q : ℝ) * (2 : ℝ) ^ 181 * ((Nat.factorial l : ℝ) * ((l + 4 : ℕ) : ℝ))
          = (((SteinCert.L366 / (l + 4) : ℕ) : ℝ) * ((l + 4 : ℕ) : ℝ)) * ((q : ℝ) * (Nat.factorial l : ℝ)) * (2 : ℝ) ^ 181 := by ring
        _ = (SteinCert.L366 : ℝ) * (SteinCert.F181 : ℝ) * (2 : ℝ) ^ 181 := by rw [hdiv_L, hq_real]
        _ = 1 * ((SteinCert.L366 : ℝ) * (SteinCert.F181 : ℝ) * (2 : ℝ) ^ 181) := by ring
    have hstep : SteinCert.innerSumNat l 0 q p2 pos neg =
        let val := (SteinCert.L366 / (l + 4)) * q * p2
        if Nat.beq (Nat.mod l 2) 0 then (pos + val, neg) else (pos, neg + val) := rfl
    rw [hstep]
    dsimp only
    simp only [zero_add, Finset.sum_range_one, add_zero, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one]
    by_cases he : Nat.beq (Nat.mod l 2) 0 = true
    · rw [if_pos he]
      have hev : Even l := (nat_beq_mod2_iff l).mp he
      rw [hev.neg_one_pow, Nat.cast_add, add_sub_right_comm, add_div, hval_div]
    · rw [if_neg he]
      have hodd : Odd l := Nat.not_even_iff_odd.mp (fun h => he ((nat_beq_mod2_iff l).mpr h))
      rw [hodd.neg_one_pow, Nat.cast_add, sub_add_eq_sub_sub, sub_div, hval_div]
      ring
  | succ m ih =>
    intro q p2 pos neg hlm hq hp2
    have hd_dvd : (l + 2 * (m + 1) + 4) ∣ SteinCert.L366 := by
      rw [← L366_eq]; exact dvd_lcmUpTo (by omega) (by omega)
    have hdiv_L : ((SteinCert.L366 / (l + 2 * (m + 1) + 4) : ℕ) : ℝ) * ((l + 2 * (m + 1) + 4 : ℕ) : ℝ) =
        (SteinCert.L366 : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.div_mul_cancel hd_dvd)
      simpa only [Nat.cast_mul] using h
    have hq_real : (q : ℝ) * ((Nat.factorial l : ℝ) * (Nat.factorial (m + 1) : ℝ)) = (SteinCert.F181 : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hq
      simpa only [Nat.cast_mul] using h
    have hp2_real : (p2 : ℝ) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ 181 := by
      have h := congrArg (Nat.cast (R := ℝ)) hp2
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have hq_next : ((m + 1) * q) * (Nat.factorial l * Nat.factorial m) = SteinCert.F181 := by
      rw [← hq, Nat.factorial_succ]; ring
    have hp2_next : (2 * p2) * 2 ^ m = 2 ^ 181 := by
      rw [← hp2, pow_succ]; ring
    have hval_div : ((((SteinCert.L366 / (l + 2 * (m + 1) + 4)) * q * p2 * 25 ^ (m + 1) : ℕ) : ℝ)) /
        (SteinCert.D0 : ℝ) =
        (25 : ℝ) ^ (m + 1) /
          ((Nat.factorial l : ℝ) * (Nat.factorial (m + 1) : ℝ) * (2 : ℝ) ^ (m + 1) *
            ((l + 2 * (m + 1) + 4 : ℕ) : ℝ)) := by
      have hD0ne : (SteinCert.D0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D0_pos.ne'
      have hden_ne : (Nat.factorial l : ℝ) * (Nat.factorial (m + 1) : ℝ) * (2 : ℝ) ^ (m + 1) *
          ((l + 2 * (m + 1) + 4 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_eq_div_iff hD0ne hden_ne, D0_cast_real, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      calc ((SteinCert.L366 / (l + 2 * (m + 1) + 4) : ℕ) : ℝ) * (q : ℝ) * (p2 : ℝ) * (25 : ℝ) ^ (m + 1) *
            ((Nat.factorial l : ℝ) * (Nat.factorial (m + 1) : ℝ) * (2 : ℝ) ^ (m + 1) *
              ((l + 2 * (m + 1) + 4 : ℕ) : ℝ))
          = (((SteinCert.L366 / (l + 2 * (m + 1) + 4) : ℕ) : ℝ) * ((l + 2 * (m + 1) + 4 : ℕ) : ℝ)) *
            ((q : ℝ) * ((Nat.factorial l : ℝ) * (Nat.factorial (m + 1) : ℝ))) *
            ((p2 : ℝ) * (2 : ℝ) ^ (m + 1)) * (25 : ℝ) ^ (m + 1) := by ring
        _ = (SteinCert.L366 : ℝ) * (SteinCert.F181 : ℝ) * (2 : ℝ) ^ 181 * (25 : ℝ) ^ (m + 1) := by
            rw [hdiv_L, hq_real, hp2_real]
        _ = (25 : ℝ) ^ (m + 1) * ((SteinCert.L366 : ℝ) * (SteinCert.F181 : ℝ) * (2 : ℝ) ^ 181) := by ring
    have hstep : SteinCert.innerSumNat l (m + 1) q p2 pos neg =
        let val := (SteinCert.L366 / (l + 2 * (m + 1) + 4)) * q * p2 * 25 ^ (m + 1)
        if Nat.beq (Nat.mod (l + (m + 1)) 2) 0 then
          SteinCert.innerSumNat l m ((m + 1) * q) (2 * p2) (pos + val) neg
        else
          SteinCert.innerSumNat l m ((m + 1) * q) (2 * p2) pos (neg + val) := rfl
    rw [hstep, Finset.sum_range_succ]
    dsimp only
    by_cases he : Nat.beq (Nat.mod (l + (m + 1)) 2) 0 = true
    · rw [if_pos he, ih ((m + 1) * q) (2 * p2) _ neg (by omega) hq_next hp2_next]
      have hev : Even (l + (m + 1)) := (nat_beq_mod2_iff (l + (m + 1))).mp he
      rw [hev.neg_one_pow, one_mul, Nat.cast_add, add_sub_right_comm, add_div, hval_div]
      ring
    · rw [if_neg he, ih ((m + 1) * q) (2 * p2) pos _ (by omega) hq_next hp2_next]
      have hodd : Odd (l + (m + 1)) := Nat.not_even_iff_odd.mp (fun h => he ((nat_beq_mod2_iff _).mpr h))
      rw [hodd.neg_one_pow, neg_mul, one_mul, Nat.cast_add, sub_add_eq_sub_sub, sub_div, hval_div]
      ring

lemma checkLeScaled_spec {z : ℤ} {scale pos neg : ℕ}
    (h : SteinCert.checkLeScaled z scale pos neg = true) :
    (z : ℝ) * (SteinCert.D0 : ℝ) ≤ (scale : ℝ) * ((pos : ℝ) - (neg : ℝ)) := by
  unfold SteinCert.checkLeScaled at h
  cases z with
  | ofNat n =>
    simp only [Nat.ble_eq] at h
    have hr : (n : ℝ) * (SteinCert.D0 : ℝ) + (scale : ℝ) * (neg : ℝ) ≤ (scale : ℝ) * (pos : ℝ) := by
      exact_mod_cast h
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    linarith
  | negSucc n =>
    simp only [Nat.ble_eq] at h
    have hr : (scale : ℝ) * (neg : ℝ) ≤ (scale : ℝ) * (pos : ℝ) + ((n + 1 : ℕ) : ℝ) * (SteinCert.D0 : ℝ) := by
      exact_mod_cast h
    rw [Int.cast_negSucc]
    push_cast at hr ⊢
    linarith

lemma checkHLoAux_sound : ∀ (L : List ℤ) (l c : ℕ),
    SteinCert.checkHLoAux L l c = true →
    l + L.length = 182 →
    c = Nat.choose 181 l →
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      evalP L u / (SteinCert.S12 : ℝ) ≤
        ∑ j ∈ range L.length, co181 (l + j) * (8 : ℝ) ^ (l + j) * u ^ j := by
  intro L
  induction L with
  | nil =>
    intro l c _ _ _ u _ _
    simp [evalP]
  | cons z rest ih =>
    intro l c hchk hlen hc u hu0 hu1
    have hstep : SteinCert.checkHLoAux (z :: rest) l c =
        let m := 181 - l
        let pn := SteinCert.innerSumNat l m c (2 ^ l) 0 0
        let scale := SteinCert.S12 * (625 * 40 ^ l)
        let cNext := c * (181 - l) / (l + 1)
        SteinCert.checkLeScaled z scale pn.1 pn.2 && SteinCert.checkHLoAux rest (l + 1) cNext := rfl
    rw [hstep, Bool.and_eq_true] at hchk
    obtain ⟨hz_ok, hrest_ok⟩ := hchk
    have hl_le : l ≤ 181 := by simp only [List.length_cons] at hlen; omega
    have hq : c * (Nat.factorial l * Nat.factorial (181 - l)) = SteinCert.F181 := by
      rw [hc, ← F181_eq, fact_eq_factorial, ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hl_le
    have hp2 : 2 ^ l * 2 ^ (181 - l) = 2 ^ 181 := by
      rw [← pow_add]; congr 1; omega
    have hpn := innerSumNat_spec l (181 - l) c (2 ^ l) 0 0 (by omega) hq hp2
    simp only [Nat.cast_zero, sub_self, zero_div, zero_add] at hpn
    have hle_z := checkLeScaled_spec hz_ok
    have hD0_pos : (0 : ℝ) < (SteinCert.D0 : ℝ) := Nat.cast_pos.mpr D0_pos
    have hS12_pos : (0 : ℝ) < (SteinCert.S12 : ℝ) := by unfold SteinCert.S12; positivity
    have hz_bound : (z : ℝ) / (SteinCert.S12 : ℝ) ≤ co181 l * (8 : ℝ) ^ l := by
      have h1 : (z : ℝ) ≤ ((SteinCert.S12 * (625 * 40 ^ l) : ℕ) : ℝ) *
          (((SteinCert.innerSumNat l (181 - l) c (2 ^ l) 0 0).1 : ℝ) -
           ((SteinCert.innerSumNat l (181 - l) c (2 ^ l) 0 0).2 : ℝ)) / (SteinCert.D0 : ℝ) := by
        rw [le_div_iff₀ hD0_pos]; exact hle_z
      rw [mul_div_assoc, hpn] at h1
      have hco_eq : (625 : ℝ) * (40 : ℝ) ^ l *
          ∑ k ∈ range (181 - l + 1),
            (-1 : ℝ) ^ (l + k) * (25 : ℝ) ^ k /
              ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ)) =
          co181 l * (8 : ℝ) ^ l := by
        unfold co181
        rw [show 181 - l + 1 = 182 - l by omega, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpow5 : (625 : ℝ) * (40 : ℝ) ^ l * (25 : ℝ) ^ k = (5 : ℝ) ^ (l + 2 * k + 4) * (8 : ℝ) ^ l := by
          have : (625 : ℝ) = 5 ^ 4 := by norm_num
          have h40 : (40 : ℝ) ^ l = 5 ^ l * 8 ^ l := by rw [← mul_pow]; norm_num
          have h25 : (25 : ℝ) ^ k = 5 ^ (2 * k) := by rw [pow_mul]; norm_num
          rw [this, h40, h25, pow_add, pow_add]; ring
        calc (625 : ℝ) * (40 : ℝ) ^ l * ((-1 : ℝ) ^ (l + k) * (25 : ℝ) ^ k /
              ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ)))
            = ((-1 : ℝ) ^ (l + k) * ((625 : ℝ) * (40 : ℝ) ^ l * (25 : ℝ) ^ k)) /
              ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ)) := by ring
          _ = ((-1 : ℝ) ^ (l + k) * ((5 : ℝ) ^ (l + 2 * k + 4) * (8 : ℝ) ^ l)) /
              ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ)) := by
              rw [hpow5]
          _ = _ := by ring
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1
      rw [div_le_iff₀ hS12_pos, ← hco_eq]
      linarith
    have hcNext : c * (181 - l) / (l + 1) = Nat.choose 181 (l + 1) := by
      rw [hc]
      have hsucc := Nat.choose_succ_right_eq 181 l
      have hpos : 0 < l + 1 := Nat.succ_pos l
      rw [← hsucc, Nat.mul_div_cancel _ hpos]
    have hrest := ih (l + 1) (c * (181 - l) / (l + 1)) hrest_ok (by simp at hlen; omega) hcNext u hu0 hu1
    rw [evalP_cons, add_div, mul_div_assoc, List.length_cons, Finset.sum_range_succ']
    simp only [add_zero, pow_zero, mul_one]
    have hshift : u * ∑ j ∈ range rest.length, co181 (l + 1 + j) * (8 : ℝ) ^ (l + 1 + j) * u ^ j =
        ∑ j ∈ range rest.length, co181 (l + (j + 1)) * (8 : ℝ) ^ (l + (j + 1)) * u ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show l + 1 + j = l + (j + 1) by omega, pow_succ]; ring
    linarith [mul_le_mul_of_nonneg_left hrest hu0]

/-- `evalP hLo u / 10^{12} ≤ steinI 3 (8 u)` for every `u ∈ [0, 1]`. -/
theorem evalP_hLo_le_steinI3 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    evalP SteinCert.hLo u / (SteinCert.S12 : ℝ) ≤ steinI 3 (8 * u) := by
  have h1 := checkHLoAux_sound SteinCert.hLo 0 1 SteinCert.hLo_valid
    (by rw [SteinCert.hLo_length]) (by simp) u hu0 hu1
  rw [SteinCert.hLo_length] at h1
  have hrew : ∑ j ∈ range 182, co181 (0 + j) * (8 : ℝ) ^ (0 + j) * u ^ j =
      ∑ j ∈ range 182, co181 j * (8 * u) ^ j := by
    refine Finset.sum_congr rfl fun j _ => by rw [zero_add, mul_pow]; ring
  rw [hrew] at h1
  exact le_trans h1 (poly181_le_steinI3 (by linarith))

lemma evalEighthScaled_spec : ∀ L : List ℤ,
    (SteinCert.evalEighthScaled L : ℝ) = (8 : ℝ) ^ (L.length - 1) * evalP L (1 / 8) := by
  intro L
  induction L with
  | nil => simp [SteinCert.evalEighthScaled, evalP]
  | cons a rest ih =>
    have hstep : SteinCert.evalEighthScaled (a :: rest) =
        Int.add (Int.mul a (Int.ofNat (Nat.pow 8 rest.length))) (SteinCert.evalEighthScaled rest) := rfl
    rw [hstep, Int_add_eq, Int_mul_eq, Nat_pow_eq, Int.ofNat_eq_natCast]
    push_cast
    rw [ih, evalP_cons, List.length_cons, Nat.add_sub_cancel]
    rcases rest with _ | ⟨b, rest'⟩
    · simp [evalP]
    · simp only [List.length_cons, Nat.add_sub_cancel]
      rw [pow_succ]; ring

lemma S12_pos_real : (0 : ℝ) < (SteinCert.S12 : ℝ) := by
  have h : 0 < SteinCert.S12 := by unfold SteinCert.S12; positivity
  exact Nat.cast_pos.mpr h

/-- **Certified lower bound `steinI 3 1 > 3 / 8`** (used by Lemma 3.2(2) and Claim 1). -/
theorem steinI_three_one_gt : (3 / 8 : ℝ) < steinI 3 1 := by
  have hpos := isPos_spec SteinCert.hLo_at_one_gt
  have hgt : (Nat.mul 3 (Nat.mul (Nat.pow 8 181) SteinCert.S12) : ℤ) <
      8 * SteinCert.evalEighthScaled SteinCert.hLo := by
    have h1 : (0 : ℤ) < 8 * SteinCert.evalEighthScaled SteinCert.hLo -
        (Nat.mul 3 (Nat.mul (Nat.pow 8 181) SteinCert.S12) : ℤ) := hpos
    omega
  have hreal_raw : ((Nat.mul 3 (Nat.mul (Nat.pow 8 181) SteinCert.S12) : ℕ) : ℝ) <
      ((8 * SteinCert.evalEighthScaled SteinCert.hLo : ℤ) : ℝ) := by
    have h := (Int.cast_lt (R := ℝ)).mpr hgt
    simpa only [Int.cast_natCast] using h
  rw [Nat_mul_eq, Nat_mul_eq, Nat_pow_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat,
    evalEighthScaled_spec, SteinCert.hLo_length] at hreal_raw
  have h181 : 182 - 1 = 181 := rfl
  rw [h181] at hreal_raw
  have h8 : (0 : ℝ) < (8 : ℝ) ^ 181 := pow_pos (by norm_num) 181
  have hS12 : (0 : ℝ) < (SteinCert.S12 : ℝ) := S12_pos_real
  have h3lt : 3 * (SteinCert.S12 : ℝ) < 8 * evalP SteinCert.hLo (1 / 8) := by
    have hmul : (8 : ℝ) ^ 181 * (3 * (SteinCert.S12 : ℝ)) < (8 : ℝ) ^ 181 * (8 * evalP SteinCert.hLo (1 / 8)) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul h8.le
  have hlt : (3 / 8 : ℝ) < evalP SteinCert.hLo (1 / 8) / (SteinCert.S12 : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8) hS12]
    linarith
  have hle := evalP_hLo_le_steinI3 (u := 1 / 8) (by norm_num) (by norm_num)
  have h8e : (8 : ℝ) * (1 / 8 : ℝ) = 1 := by norm_num
  rw [h8e] at hle
  linarith

/-! ## Part 5: Soundness of All 5 Certified Stein-Kernel Minorants on `[0, ∞)` -/

/-- Real evaluation of a minorant `p(x) = (a - b x + c x² - d x⁴) / 10^{12}`. -/
noncomputable def minorantEval (m : MinorantData) (x : ℝ) : ℝ :=
  ((m.a12 : ℝ) - (m.b12 : ℝ) * x + (m.c12 : ℝ) * x ^ 2 - (m.d12 : ℝ) * x ^ 4) / (SteinCert.S12 : ℝ)

lemma allNonneg_spec {L : List ℤ} (h : SteinCert.allNonneg L = true) :
    ∀ a ∈ L, (0 : ℝ) ≤ (a : ℝ) := by
  induction L with
  | nil => intro _ ha; simp at ha
  | cons x xs ih =>
    have hstep : SteinCert.allNonneg (x :: xs) = (SteinCert.isNonneg x && SteinCert.allNonneg xs) := rfl
    rw [hstep, Bool.and_eq_true] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · cases a with
      | ofNat n => simp
      | negSucc n => simp [SteinCert.isNonneg] at h
    · exact ih h.2 a hmem

lemma length_subMinorant (m : MinorantData) :
    (SteinCert.subMinorant m SteinCert.hLo).length = 182 := by
  have hlen := SteinCert.hLo_length
  rcases h : SteinCert.hLo with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, rest⟩⟩⟩⟩⟩ <;>
    simp [h] at hlen
  simp [SteinCert.subMinorant, hlen]

lemma evalP_subMinorant (m : MinorantData) (u : ℝ) :
    evalP (SteinCert.subMinorant m SteinCert.hLo) u =
      evalP SteinCert.hLo u - (SteinCert.S12 : ℝ) * minorantEval m (8 * u) := by
  have hlen := SteinCert.hLo_length
  rcases h : SteinCert.hLo with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, rest⟩⟩⟩⟩⟩ <;>
    simp [h] at hlen
  unfold SteinCert.subMinorant minorantEval
  have hS12 : (SteinCert.S12 : ℝ) ≠ 0 := S12_pos_real.ne'
  rw [mul_div_cancel₀ _ hS12]
  simp only [evalP_cons, Int_add_eq, Int_sub_eq, Nat_mul_eq, Int.ofNat_eq_natCast]
  push_cast
  ring

lemma length_subL1 (L : List ℤ) : (SteinCert.subL1 L).length = L.length := by
  unfold SteinCert.subL1
  exact length_subL Int.add (fun x => x + x) 0 L

lemma rowEval_subL1 {n : ℕ} {L : List ℤ} (hL : L.length = n + 1) (w : ℝ) :
    rowEval n w (SteinCert.subL1 L) = (2 : ℝ) ^ n * rowEval n (w / 2) L :=
  rowEval_subL hL w

lemma rowEval_subR1 {n : ℕ} {L : List ℤ} (hL : L.length = n + 1) (w : ℝ) :
    rowEval n w (SteinCert.subR1 L) = (2 : ℝ) ^ n * rowEval n ((1 + w) / 2) L :=
  rowEval_subR hL w

lemma minorant_tail_nonpos {m : MinorantData} (htail : SteinCert.checkTail m = true)
    {x : ℝ} (hx8 : 8 < x) : minorantEval m x ≤ 0 := by
  unfold SteinCert.checkTail at htail
  simp only [Bool.and_eq_true, Nat.ble_eq] at htail
  have hc_le : (m.c12 : ℝ) ≤ 128 * (m.d12 : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr htail.1
    simpa only [Nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using h
  have hp8 : (m.a12 : ℝ) + 64 * (m.c12 : ℝ) ≤ 8 * (m.b12 : ℝ) + 4096 * (m.d12 : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr htail.2
    simpa only [Nat_add_eq, Nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  unfold minorantEval
  apply div_nonpos_of_nonpos_of_nonneg _ S12_pos_real.le
  have hx_sub : 0 ≤ x - 8 := by linarith
  have hx2_sub : 0 ≤ x ^ 2 - 64 := by nlinarith
  have hdiff : ((m.a12 : ℝ) - (m.b12 : ℝ) * x + (m.c12 : ℝ) * x ^ 2 - (m.d12 : ℝ) * x ^ 4) -
      ((m.a12 : ℝ) - (m.b12 : ℝ) * 8 + (m.c12 : ℝ) * 64 - (m.d12 : ℝ) * 4096) =
      -(m.b12 : ℝ) * (x - 8) + ((m.c12 : ℝ) - (m.d12 : ℝ) * (x ^ 2 + 64)) * (x ^ 2 - 64) := by ring
  have hterm1 : -(m.b12 : ℝ) * (x - 8) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m.b12]
  have hterm2 : ((m.c12 : ℝ) - (m.d12 : ℝ) * (x ^ 2 + 64)) * (x ^ 2 - 64) ≤ 0 := by
    have hcd : (m.c12 : ℝ) - (m.d12 : ℝ) * (x ^ 2 + 64) ≤ 0 := by
      have h128 : 128 ≤ x ^ 2 + 64 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) m.d12]
    exact mul_nonpos_of_nonpos_of_nonneg hcd hx2_sub
  linarith

/-- Soundness of the 4-leaf Bernstein check for a minorant `m` on ALL `x ≥ 0`. -/
theorem minorant_le_steinI3_of_check {m : MinorantData} (h : SteinCert.checkMinorant m = true)
    {x : ℝ} (hx : 0 ≤ x) : minorantEval m x ≤ steinI 3 x := by
  unfold SteinCert.checkMinorant at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨htail, hR⟩, hLR⟩, hLLR⟩, hLLL⟩ := h
  rcases le_or_gt x 8 with hx8 | hx8
  · -- Compact interval `x ∈ [0, 8]`: set `u = x / 8 ∈ [0, 1]`.
    set p := SteinCert.subMinorant m SteinCert.hLo
    have hp_len : p.length = 182 := length_subMinorant m
    set B := SteinCert.toBL1 p
    have hB_len : B.length = 182 := by
      dsimp [B, SteinCert.toBL1]; rw [length_toBL, hp_len]
    have hBL_len : (SteinCert.subL1 B).length = 182 := by rw [length_subL1, hB_len]
    have hBLL_len : (SteinCert.subL1 (SteinCert.subL1 B)).length = 182 := by rw [length_subL1, hBL_len]
    have hrow_eq : ∀ u : ℝ, rowEval 181 u B = evalP p u := fun u => by
      unfold rowEval
      dsimp [B, SteinCert.toBL1]
      exact hevG_toBL cast_hadd cast_hz hp_len u
    have heval_nn : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ evalP p u := by
      intro u hu0 hu1
      rw [← hrow_eq u]
      rcases le_total u (1 / 2) with hu12 | hu12
      · rcases le_total u (1 / 4) with hu14 | hu14
        · rcases le_total u (1 / 8) with hu18 | hu18
          · -- Leaf `[0, 1/8]`: `w = 8 u ∈ [0, 1]`
            have hnn : 0 ≤ rowEval 181 (8 * u) (SteinCert.subL1 (SteinCert.subL1 (SteinCert.subL1 B))) :=
              hevG_nonneg (allNonneg_spec hLLL) 181 (by linarith) (by linarith)
            rw [rowEval_subL1 hBLL_len, rowEval_subL1 hBL_len, rowEval_subL1 hB_len] at hnn
            have hu_eq : 8 * u / 2 / 2 / 2 = u := by ring
            rw [hu_eq] at hnn
            exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
              (nonneg_of_mul_nonneg_right hnn (by positivity)) (by positivity)) (by positivity)
          · -- Leaf `[1/8, 1/4]`: `w = 8 u - 1 ∈ [0, 1]`
            have hnn : 0 ≤ rowEval 181 (8 * u - 1) (SteinCert.subR1 (SteinCert.subL1 (SteinCert.subL1 B))) :=
              hevG_nonneg (allNonneg_spec hLLR) 181 (by linarith) (by linarith)
            rw [rowEval_subR1 hBLL_len, rowEval_subL1 hBL_len, rowEval_subL1 hB_len] at hnn
            have hu_eq : (1 + (8 * u - 1)) / 2 / 2 / 2 = u := by ring
            rw [hu_eq] at hnn
            exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
              (nonneg_of_mul_nonneg_right hnn (by positivity)) (by positivity)) (by positivity)
        · -- Leaf `[1/4, 1/2]`: `w = 4 u - 1 ∈ [0, 1]`
          have hnn : 0 ≤ rowEval 181 (4 * u - 1) (SteinCert.subR1 (SteinCert.subL1 B)) :=
            hevG_nonneg (allNonneg_spec hLR) 181 (by linarith) (by linarith)
          rw [rowEval_subR1 hBL_len, rowEval_subL1 hB_len] at hnn
          have hu_eq : (1 + (4 * u - 1)) / 2 / 2 = u := by ring
          rw [hu_eq] at hnn
          exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hnn (by positivity)) (by positivity)
      · -- Leaf `[1/2, 1]`: `w = 2 u - 1 ∈ [0, 1]`
        have hnn : 0 ≤ rowEval 181 (2 * u - 1) (SteinCert.subR1 B) :=
          hevG_nonneg (allNonneg_spec hR) 181 (by linarith) (by linarith)
        rw [rowEval_subR1 hB_len] at hnn
        have hu_eq : (1 + (2 * u - 1)) / 2 = u := by ring
        rw [hu_eq] at hnn
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
    set u : ℝ := x / 8
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hnn := heval_nn u hu0 hu1
    dsimp [p] at hnn
    rw [evalP_subMinorant, show 8 * u = x by dsimp [u]; ring] at hnn
    have hle1 : minorantEval m x ≤ evalP SteinCert.hLo u / (SteinCert.S12 : ℝ) := by
      rw [le_div_iff₀ S12_pos_real]; linarith
    have hle2 := evalP_hLo_le_steinI3 hu0 hu1
    rw [show 8 * u = x by dsimp [u]; ring] at hle2
    exact le_trans hle1 hle2
  · exact le_trans (minorant_tail_nonpos htail hx8) (steinI_nonneg 3 x)

/-- Indexed family of the 5 certified Stein-kernel minorants. -/
def minorantOfFin : Fin 5 → MinorantData
  | ⟨0, _⟩ => SteinCert.minorant0
  | ⟨1, _⟩ => SteinCert.minorant1
  | ⟨2, _⟩ => SteinCert.minorant2
  | ⟨3, _⟩ => SteinCert.minorant3
  | ⟨4, _⟩ => SteinCert.minorant4

/-- **Certified Global Minorant Theorem**: for every `j : Fin 5` and every `x ≥ 0`,
`minorantEval (minorantOfFin j) x ≤ steinI 3 x`. -/
theorem minorant_le_steinI3 (j : Fin 5) {x : ℝ} (hx : 0 ≤ x) :
    minorantEval (minorantOfFin j) x ≤ steinI 3 x := by
  fin_cases j
  · exact minorant_le_steinI3_of_check SteinCert.minorant0_ok hx
  · exact minorant_le_steinI3_of_check SteinCert.minorant1_ok hx
  · exact minorant_le_steinI3_of_check SteinCert.minorant2_ok hx
  · exact minorant_le_steinI3_of_check SteinCert.minorant3_ok hx
  · exact minorant_le_steinI3_of_check SteinCert.minorant4_ok hx

end YuQ9.Base97.Stein


