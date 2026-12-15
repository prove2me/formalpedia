-- Prove2me | Definitions.hex_d9.hex_84.Def_YuQ9_E702
-- name    : YuQ9_E702
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T01:01:23.235897+00:00
-- url     : https://prove2.me/theorems/d9842828-5dfe-58e5-8209-1fc75ec0751a

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Definitions.hex_36.hex_a5.Def_YuQ9_E701
import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_61.hex_ed.Def_YuQ9_E700
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Ball96ExtSound`: Complete Soundness of `YuQ9.Cert.Ball96Ext`

Re-exports all core transcendental soundness theorems from `YuQ9.Cert.Ball96ExtCoreSound`
(`powNat`, `scalePow2`, `ln2Ball`, `piBall`, `halfPiBall`, `twoPiBall`, `sqrt2Ball`, `sqrtPiBall`,
`invSqrtPiBall`, `sqrt2DivPiBall`, `exp`, `log`, `sin`, `cos`, `cos2pi`, `rpow`, `h2Ball`) and
proves real soundness (`Bmem`) for:
* `B.erfc` (`erfcReal x = 1 - (2 / √π) ∫₀ˣ exp(-t²) dt = (2 / √π) ∫_x^∞ exp(-t²) dt`)
* `B.erf` (`erfReal x = 1 - erfcReal x`)
* `B.PhiNeg` (`Φ(-x) = (1 / 2) erfc(x / √2)`)
* `B.Phi` (`Φ(x) = (1 / 2) erfc(-x / √2)`)
-/

namespace YuHalf.Cert

/-! ## 1. Real Definitions & Analytic Properties of `erfIntReal`, `erfcReal`, `PhiReal` -/

/-- Gaussian error integral `∫₀ˣ exp(-t²) dt`. -/
noncomputable def erfIntReal (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))

/-- Complementary error function `erfc(x) = 1 - (2 / √π) ∫₀ˣ exp(-t²) dt`. -/
noncomputable def erfcReal (x : ℝ) : ℝ :=
  1 - (2 / Real.sqrt Real.pi) * erfIntReal x

/-- Error function `erf(x) = (2 / √π) ∫₀ˣ exp(-t²) dt = 1 - erfc(x)`. -/
noncomputable def erfReal (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * erfIntReal x

/-- Standard Gaussian upper tail `Φ(-x) = (1 / 2) erfc(x / √2)`. -/
noncomputable def PhiNegReal (x : ℝ) : ℝ :=
  (1 / 2) * erfcReal (x / Real.sqrt 2)

/-- Standard Gaussian CDF `Φ(x) = (1 / 2) erfc(-x / √2)`. -/
noncomputable def PhiReal (x : ℝ) : ℝ :=
  (1 / 2) * erfcReal (-x / Real.sqrt 2)

theorem erfIntReal_zero : erfIntReal 0 = 0 := by
  simp [erfIntReal]

theorem erfcReal_zero : erfcReal 0 = 1 := by
  simp [erfcReal, erfIntReal_zero]

theorem erfReal_eq_one_sub_erfcReal (x : ℝ) : erfReal x = 1 - erfcReal x := by
  unfold erfReal erfcReal; ring

theorem hasDerivAt_erfIntReal (x : ℝ) :
    HasDerivAt erfIntReal (Real.exp (-(x ^ 2))) x := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

theorem hasDerivAt_erfcReal (x : ℝ) :
    HasDerivAt erfcReal (-(2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2))) x := by
  unfold erfcReal
  have h := (hasDerivAt_erfIntReal x).const_mul (2 / Real.sqrt Real.pi)
  exact ((hasDerivAt_const x (1 : ℝ)).sub h).congr_deriv (by ring)

theorem continuous_erfcReal : Continuous erfcReal :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erfcReal x).continuousAt

theorem antitone_erfcReal : Antitone erfcReal := by
  intro a b hab
  have hneg := le_of_hasDerivAt_nonneg hab continuous_erfcReal.neg.continuousOn
    (fun x _ => (hasDerivAt_erfcReal x).neg)
    (fun x _ => by
      have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hexp : 0 < Real.exp (-(x ^ 2)) := Real.exp_pos _
      have hpos : 0 < (2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2)) := by positivity
      linarith)
  change -erfcReal a ≤ -erfcReal b at hneg
  linarith

theorem erfIntReal_neg (x : ℝ) : erfIntReal (-x) = -erfIntReal x := by
  let g : ℝ → ℝ := fun t => erfIntReal (-t) + erfIntReal t
  have hg0 : g 0 = 0 := by simp [g, erfIntReal_zero]
  have hg' : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun z => erfIntReal (-z)) (Real.exp (-((-t) ^ 2)) * (-1)) t :=
      (hasDerivAt_erfIntReal (-t)).comp t (hasDerivAt_id t).neg
    exact (h1.add (hasDerivAt_erfIntReal t)).congr_deriv (by rw [neg_sq]; ring)
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg' t).continuousAt
  have hconst : g x = g 0 := by
    rcases le_total 0 x with hx | hx
    · have h1 := le_of_hasDerivAt_nonneg hx hcont.continuousOn (fun t _ => hg' t) (fun _ _ => le_rfl)
      have h2 := le_of_hasDerivAt_nonneg hx hcont.neg.continuousOn
        (fun t _ => (hg' t).neg) (fun _ _ => by simp)
      change -g 0 ≤ -g x at h2
      linarith
    · have h1 := le_of_hasDerivAt_nonneg hx hcont.continuousOn (fun t _ => hg' t) (fun _ _ => le_rfl)
      have h2 := le_of_hasDerivAt_nonneg hx hcont.neg.continuousOn
        (fun t _ => (hg' t).neg) (fun _ _ => by simp)
      change -g x ≤ -g 0 at h2
      linarith
  have : erfIntReal (-x) + erfIntReal x = 0 := hconst.trans hg0
  linarith

theorem erfcReal_neg (x : ℝ) : erfcReal (-x) = 2 - erfcReal x := by
  unfold erfcReal
  rw [erfIntReal_neg]
  ring

theorem tendsto_erfcReal_atTop : Filter.Tendsto erfcReal Filter.atTop (nhds 0) := by
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2)))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    have h := integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
    have heq : (fun t : ℝ => Real.exp (-(t ^ 2))) = (fun t : ℝ => Real.exp (-1 * t ^ 2)) := by
      ext t; ring_nf
    rw [heq]
    exact h.integrableOn
  have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
    have h := integral_gaussian_Ioi (1 : ℝ)
    simp only [div_one] at h
    have heq : (fun t : ℝ => Real.exp (-(t ^ 2))) = (fun t : ℝ => Real.exp (-1 * t ^ 2)) := by
      ext t; ring_nf
    rw [heq]; exact h
  have htend : Filter.Tendsto erfIntReal Filter.atTop (nhds (Real.sqrt Real.pi / 2)) := by
    rw [← hval]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id
  have hmul : Filter.Tendsto (fun x => (2 / Real.sqrt Real.pi) * erfIntReal x)
      Filter.atTop (nhds ((2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2))) :=
    htend.const_mul (2 / Real.sqrt Real.pi)
  have h1 : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsq]
  rw [h1] at hmul
  have hsub : Filter.Tendsto (fun x => 1 - (2 / Real.sqrt Real.pi) * erfIntReal x)
      Filter.atTop (nhds (1 - 1)) := tendsto_const_nhds.sub hmul
  rw [sub_self] at hsub
  exact hsub

theorem erfcReal_nonneg (x : ℝ) : 0 ≤ erfcReal x := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ y in Filter.atTop, erfcReal y < erfcReal x / 2 := by
    filter_upwards [Filter.eventually_ge_atTop x] with y hy
    have hle : erfcReal y ≤ erfcReal x := antitone_erfcReal hy
    linarith
  have hlim : (0 : ℝ) ≤ erfcReal x / 2 :=
    le_of_tendsto tendsto_erfcReal_atTop (hev.mono fun _ hy => hy.le)
  linarith

theorem erfcReal_le_one {x : ℝ} (hx : 0 ≤ x) : erfcReal x ≤ 1 := by
  rw [← erfcReal_zero]; exact antitone_erfcReal hx

/-! ## 2. Alternating Taylor Series for `erfIntReal` on `[0, M]` -/

noncomputable def expNegPartSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-u) ^ j / (j.factorial : ℝ)

private theorem hasDerivAt_expNegPartSum (n : ℕ) (u : ℝ) :
    HasDerivAt (expNegPartSum (n + 1)) (-expNegPartSum n u) u := by
  induction n with
  | zero =>
    have hfn : expNegPartSum 1 = fun _ : ℝ => (1 : ℝ) := by ext x; simp [expNegPartSum]
    have hrhs : -expNegPartSum 0 u = 0 := by simp [expNegPartSum]
    rw [hfn, hrhs]; exact hasDerivAt_const u 1
  | succ k ih =>
    have hfn : expNegPartSum (k + 2) =
        fun x => expNegPartSum (k + 1) x + (-x) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      ext x; unfold expNegPartSum; exact Finset.sum_range_succ _ (k + 1)
    have hrhs : -expNegPartSum (k + 1) u = -expNegPartSum k u + -((-u) ^ k / (k.factorial : ℝ)) := by
      unfold expNegPartSum; rw [Finset.sum_range_succ]; ring
    rw [hfn, hrhs]
    refine ih.add ?_
    have h1 : HasDerivAt (fun x : ℝ => (-x) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (-u) ^ k * (-1)) u :=
      ((hasDerivAt_id u).neg).pow (k + 1)
    refine (h1.div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hne]

theorem abs_exp_neg_sub_partSum_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - expNegPartSum n u| ≤ u ^ n / (n.factorial : ℝ) := by
  induction n generalizing u with
  | zero =>
    simp only [expNegPartSum, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ k ih =>
    let R : ℝ → ℝ := fun x => Real.exp (-x) - expNegPartSum (k + 1) x
    let Bnd : ℝ → ℝ := fun x => x ^ (k + 1) / ((k + 1).factorial : ℝ)
    have hR0 : R 0 = 0 := by simp [R, expNegPartSum, Finset.sum_range_succ']
    have hB0 : Bnd 0 = 0 := by simp [Bnd]
    have hR' : ∀ x, HasDerivAt R (-(Real.exp (-x) - expNegPartSum k x)) x := by
      intro x
      have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
      exact (he.sub (hasDerivAt_expNegPartSum k x)).congr_deriv (by ring)
    have hB' : ∀ x, HasDerivAt Bnd (x ^ k / (k.factorial : ℝ)) x := by
      intro x
      have hp : HasDerivAt (fun z : ℝ => z ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
        simpa using hasDerivAt_pow (k + 1) x
      refine (hp.div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hne]
    have h1 : 0 ≤ Bnd u - R u := by
      have h := le_of_hasDerivAt_nonneg hu
        (fun x _ => ((hB' x).sub (hR' x)).continuousAt.continuousWithinAt)
        (fun x _ => (hB' x).sub (hR' x))
        (fun x hx => by have := (abs_le.mp (ih hx.1.le)).1; linarith)
      change Bnd 0 - R 0 ≤ Bnd u - R u at h
      linarith [hB0, hR0]
    have h2 : 0 ≤ Bnd u + R u := by
      have h := le_of_hasDerivAt_nonneg hu
        (fun x _ => ((hB' x).add (hR' x)).continuousAt.continuousWithinAt)
        (fun x _ => (hB' x).add (hR' x))
        (fun x hx => by have := (abs_le.mp (ih hx.1.le)).2; linarith)
      change Bnd 0 + R 0 ≤ Bnd u + R u at h
      linarith [hB0, hR0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def erfIntPartSum (n : ℕ) (e : ℝ) : ℝ :=
  e * ∑ j ∈ Finset.range n, (-(e ^ 2)) ^ j / ((2 * j + 1 : ℝ) * (j.factorial : ℝ))

private theorem erfIntPartSum_eq_sum (n : ℕ) (e : ℝ) :
    erfIntPartSum n e = ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ j * e ^ (2 * j + 1) / ((2 * j + 1 : ℝ) * (j.factorial : ℝ)) := by
  unfold erfIntPartSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : e * (-(e ^ 2)) ^ j = (-1 : ℝ) ^ j * e ^ (2 * j + 1) := by
    rw [show -(e ^ 2) = (-1 : ℝ) * e ^ 2 by ring, mul_pow, ← pow_mul, pow_succ']; ring
  rw [← mul_div_assoc, hp]

private theorem hasDerivAt_erfIntPartSum (n : ℕ) (e : ℝ) :
    HasDerivAt (erfIntPartSum n) (expNegPartSum n (e ^ 2)) e := by
  have hfn : erfIntPartSum n = fun x => ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1 : ℝ) * (j.factorial : ℝ)) := by
    ext x; exact erfIntPartSum_eq_sum n x
  rw [hfn]; unfold expNegPartSum
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hp : HasDerivAt (fun x : ℝ => x ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * e ^ (2 * j)) e := by
    simpa using hasDerivAt_pow (2 * j + 1) e
  refine ((hp.const_mul ((-1 : ℝ) ^ j)).div_const ((2 * j + 1 : ℝ) * (j.factorial : ℝ))).congr_deriv ?_
  have h2j1 : (2 * j + 1 : ℝ) ≠ 0 := by positivity
  have hc : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
  rw [hc, show -(e ^ 2) = (-1 : ℝ) * e ^ 2 by ring, mul_pow, ← pow_mul]
  field_simp [h2j1]

theorem abs_erfIntReal_sub_partSum_le (n : ℕ) {e M : ℝ} (he0 : 0 ≤ e) (heM : e ≤ M) :
    |erfIntReal e - erfIntPartSum n e| ≤ e * (M ^ 2) ^ n / (n.factorial : ℝ) := by
  let E : ℝ → ℝ := fun t => erfIntReal t - erfIntPartSum n t
  have hE0 : E 0 = 0 := by simp [E, erfIntReal_zero, erfIntPartSum]
  have hE' : ∀ t, HasDerivAt E (Real.exp (-(t ^ 2)) - expNegPartSum n (t ^ 2)) t :=
    fun t => (hasDerivAt_erfIntReal t).sub (hasDerivAt_erfIntPartSum n t)
  let C : ℝ := (M ^ 2) ^ n / (n.factorial : ℝ)
  have hbd : ∀ t ∈ Set.Ioo 0 e, |Real.exp (-(t ^ 2)) - expNegPartSum n (t ^ 2)| ≤ C := by
    intro t ht
    have ht2 : t ^ 2 ≤ M ^ 2 := by nlinarith [ht.1, ht.2, heM]
    exact (abs_exp_neg_sub_partSum_le n (sq_nonneg t)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg t) ht2 n) (by positivity))
  have h1 : 0 ≤ C * e - E e := by
    have h := le_of_hasDerivAt_nonneg he0
      (fun t _ => (((hasDerivAt_id t).const_mul C).sub (hE' t)).continuousAt.continuousWithinAt)
      (fun t _ => ((hasDerivAt_id t).const_mul C).sub (hE' t))
      (fun t ht => by
        have := (abs_le.mp (hbd t ht)).2
        simp only [mul_one]; linarith)
    change C * 0 - E 0 ≤ C * e - E e at h
    linarith [hE0]
  have h2 : 0 ≤ C * e + E e := by
    have h := le_of_hasDerivAt_nonneg he0
      (fun t _ => (((hasDerivAt_id t).const_mul C).add (hE' t)).continuousAt.continuousWithinAt)
      (fun t _ => ((hasDerivAt_id t).const_mul C).add (hE' t))
      (fun t ht => by
        have := (abs_le.mp (hbd t ht)).1
        simp only [mul_one]; linarith)
    change C * 0 + E 0 ≤ C * e + E e at h
    linarith [hE0]
  have hCe : C * e = e * (M ^ 2) ^ n / (n.factorial : ℝ) := by simp only [C]; ring
  rw [← hCe]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def erfIntTail (w : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (-w) ^ j * ((2 * k + 1 : ℝ) * (k.factorial : ℝ)) /
      ((2 * (k + j) + 1 : ℝ) * ((k + j).factorial : ℝ))

private theorem erfIntTail_zero_right (w : ℝ) (k : ℕ) : erfIntTail w k 0 = 1 := by
  unfold erfIntTail
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero,
    Nat.cast_zero]
  have hne : (2 * (k : ℝ) + 1) * (k.factorial : ℝ) ≠ 0 := by positivity
  exact div_self hne

private theorem erfIntTail_zero_left (e : ℝ) (m : ℕ) :
    e * erfIntTail (e ^ 2) 0 m = erfIntPartSum (m + 1) e := by
  unfold erfIntTail erfIntPartSum
  congr 1
  refine Finset.sum_congr rfl fun j _ => by simp

private theorem erfIntTail_step (w : ℝ) (k m : ℕ) :
    1 - (w * ((2 * (k + 1 : ℝ) - 1) / ((2 * (k + 1 : ℝ) + 1) * (k + 1 : ℝ)))) *
        erfIntTail w (k + 1) m = erfIntTail w k (m + 1) := by
  unfold erfIntTail
  have h0 : (-w) ^ 0 * ((2 * k + 1 : ℝ) * (k.factorial : ℝ)) /
      ((2 * (k + (0 : ℕ) : ℝ) + 1) * ((k + 0).factorial : ℝ)) = 1 := by
    simp only [pow_zero, one_mul, add_zero, Nat.cast_zero]
    exact div_self (by positivity)
  rw [Finset.sum_range_succ' _ (m + 1), h0, Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range (m + 1),
      w * ((2 * (k + 1 : ℝ) - 1) / ((2 * (k + 1 : ℝ) + 1) * (k + 1 : ℝ))) *
        ((-w) ^ j * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * ((k + 1).factorial : ℝ)) /
          ((2 * (((k + 1 : ℕ) : ℝ) + (j : ℝ)) + 1) * ((k + 1 + j).factorial : ℝ))) =
      -∑ j ∈ Finset.range (m + 1),
        (-w) ^ (j + 1) * ((2 * (k : ℝ) + 1) * (k.factorial : ℝ)) /
          ((2 * ((k : ℝ) + ((j + 1 : ℕ) : ℝ)) + 1) * ((k + (j + 1)).factorial : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2k3 : (2 * (k + 1 : ℝ) + 1) ≠ 0 := by positivity
    rw [show k + 1 + j = k + (j + 1) by omega, Nat.factorial_succ, pow_succ']
    push_cast
    field_simp [hk1, h2k3]
    ring
  rw [hsum]; ring

theorem Bmem_erfIntExtHorner {wB : B} {w : ℝ} (hw : Bmem wB w) (k : ℕ) :
    ∀ (m : ℕ) {accB : B}, Bmem accB (erfIntTail w k m) →
      Bmem (B.erfIntExtHorner wB k accB) (erfIntTail w 0 (k + m)) := by
  induction k with
  | zero => intro m accB hacc; simpa [B.erfIntExtHorner] using hacc
  | succ k ih =>
    intro m accB hacc
    unfold B.erfIntExtHorner; rw [B.withStrict_eq]
    have hrat : Bmem (B.erfRatioExtB k)
        ((2 * (k + 1 : ℝ) - 1) / ((2 * (k + 1 : ℝ) + 1) * (k + 1 : ℝ))) := by
      rw [B.erfRatioExtB_eq]
      have hc : ((Int.ofNat (Nat.sub (Nat.mul 2 (Nat.add k 1)) 1) : ℤ) : ℝ) /
          ((Nat.mul (Nat.add (Nat.mul 2 (Nat.add k 1)) 1) (Nat.add k 1) : ℕ) : ℝ) =
          (2 * (k + 1 : ℝ) - 1) / ((2 * (k + 1 : ℝ) + 1) * (k + 1 : ℝ)) := by
        simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * (k + 1))]
        push_cast; ring
      rw [← hc]; exact Bmem_ofRat _ _
    have hstep : Bmem (B.sub B.one (B.mul (B.mul wB (B.erfRatioExtB k)) accB))
        (erfIntTail w k (m + 1)) := by
      rw [← erfIntTail_step]; exact Bmem_sub Bmem_one (Bmem_mul (Bmem_mul hw hrat) hacc)
    have hres := ih (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at hres

theorem Bmem_erfIntSeries {p : B} {x M : ℝ} (hp : Bmem p x) (hx0 : 0 ≤ x) (hxM : x ≤ M)
    (n pad : ℕ) (hpad : M * (M ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ (pad : ℝ) / 2 ^ 96) :
    Bmem (B.erfIntSeries p n pad) (erfIntReal x) := by
  unfold B.erfIntSeries
  have hpoly : Bmem (B.mul p (B.erfIntExtHorner (B.sq p) n B.one)) (erfIntPartSum (n + 1) x) := by
    rw [← erfIntTail_zero_left x n]
    exact Bmem_mul hp (Bmem_erfIntExtHorner (Bmem_sq hp) n 0 (by rw [erfIntTail_zero_right]; exact Bmem_one))
  refine Bmem_padRadius_plain hpoly fun _ => ?_
  refine (abs_erfIntReal_sub_partSum_le (n + 1) hx0 hxM).trans ?_
  have h1 : x * (M ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
      M * (M ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxM (by positivity)) (by positivity)
  exact h1.trans hpad

/-! ## 3. Alternating Asymptotic Bracket for `erfcReal` (All `x > 0`, All `m`) -/

/-- Odd double factorial `dfactOdd j = (2j - 1)!!` (`1, 1, 3, 15, 105, ...`). -/
def dfactOdd : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * dfactOdd k

private theorem dfactOdd_pos (j : ℕ) : 0 < dfactOdd j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ k ih => unfold dfactOdd; positivity

/-- Asymptotic polynomial `A_m(x) = ∑_{j=0}^{m-1} (-1)^j (2j-1)!! / (2 x^2)^j`. -/
noncomputable def erfcAsympPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (dfactOdd j : ℝ) / (2 * x ^ 2) ^ j

/-- Asymptotic approximation `S_m(x) = (exp(-x²) / (√π x)) A_m(x)`. -/
noncomputable def erfcAsymp (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2)) * (Real.sqrt Real.pi)⁻¹ / x * erfcAsympPoly m x

private theorem erfcAsymp_eq_sum (m : ℕ) (x : ℝ) :
    erfcAsymp m x = ∑ j ∈ Finset.range m,
      (Real.sqrt Real.pi)⁻¹ * ((-1 : ℝ) ^ j * (dfactOdd j : ℝ) / (2 : ℝ) ^ j) *
        (Real.exp (-(x ^ 2)) * (x ^ (2 * j + 1))⁻¹) := by
  unfold erfcAsymp erfcAsympPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← pow_mul, pow_succ']
  ring

private theorem hasDerivAt_erfcAsymp_term (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ => (Real.sqrt Real.pi)⁻¹ * ((-1 : ℝ) ^ j * (dfactOdd j : ℝ) / (2 : ℝ) ^ j) *
        (Real.exp (-(t ^ 2)) * (t ^ (2 * j + 1))⁻¹))
      ((Real.sqrt Real.pi)⁻¹ * 2 * (-1 : ℝ) ^ (j + 1) * (dfactOdd (j + 1) : ℝ) / (2 : ℝ) ^ (j + 1) *
          (Real.exp (-(x ^ 2)) * (x ^ (2 * (j + 1)))⁻¹) -
       (Real.sqrt Real.pi)⁻¹ * 2 * (-1 : ℝ) ^ j * (dfactOdd j : ℝ) / (2 : ℝ) ^ j *
          (Real.exp (-(x ^ 2)) * (x ^ (2 * j))⁻¹)) x := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2))) (Real.exp (-(x ^ 2)) * (-2 * x)) x := by
    have hsq : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-2 * x) x := by
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact hp2.neg.congr_deriv (by ring)
    exact (Real.hasDerivAt_exp (-(x ^ 2))).comp x hsq
  have hp : HasDerivAt (fun t : ℝ => (t ^ (2 * j + 1))⁻¹)
      (-((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j) / (x ^ (2 * j + 1)) ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j)) x := by
      simpa using hasDerivAt_pow (2 * j + 1) x
    exact (h1.inv (pow_ne_zero _ hx.ne')).congr_deriv (by ring)
  refine ((he.mul hp).const_mul _).congr_deriv ?_
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hxj : x ≠ 0 := hx.ne'
  simp only [dfactOdd, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [pow_succ (2 : ℝ) j, pow_succ (-1 : ℝ) j,
    show 2 * (j + 1) = 2 * j + 2 by omega,
    show x ^ (2 * j + 1) = x ^ (2 * j) * x by rw [pow_succ],
    show x ^ (2 * j + 2) = x ^ (2 * j) * x ^ 2 by rw [pow_add]]
  have hxp : x ^ (2 * j) ≠ 0 := pow_ne_zero _ hxj
  field_simp [h2j, hxj, hxp]
  ring

private theorem hasDerivAt_erfcReal_sub_asymp (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => erfcReal t - erfcAsymp m t)
      (-((Real.sqrt Real.pi)⁻¹ * 2 * (-1 : ℝ) ^ m * (dfactOdd m : ℝ) / (2 : ℝ) ^ m *
        (Real.exp (-(x ^ 2)) * (x ^ (2 * m))⁻¹))) x := by
  have hS : HasDerivAt (erfcAsymp m)
      ((Real.sqrt Real.pi)⁻¹ * 2 * (-1 : ℝ) ^ m * (dfactOdd m : ℝ) / (2 : ℝ) ^ m *
          (Real.exp (-(x ^ 2)) * (x ^ (2 * m))⁻¹) -
       (Real.sqrt Real.pi)⁻¹ * 2 * (-1 : ℝ) ^ 0 * (dfactOdd 0 : ℝ) / (2 : ℝ) ^ 0 *
          (Real.exp (-(x ^ 2)) * (x ^ (2 * 0))⁻¹)) x := by
    have hfn : erfcAsymp m = fun t => ∑ j ∈ Finset.range m,
        (Real.sqrt Real.pi)⁻¹ * ((-1 : ℝ) ^ j * (dfactOdd j : ℝ) / (2 : ℝ) ^ j) *
          (Real.exp (-(t ^ 2)) * (t ^ (2 * j + 1))⁻¹) := by
      ext t; exact erfcAsymp_eq_sum m t
    rw [hfn]
    refine (HasDerivAt.fun_sum fun j _ => hasDerivAt_erfcAsymp_term j hx).congr_deriv ?_
    exact Finset.sum_range_sub (fun j =>
      (Real.sqrt Real.pi)⁻¹ * 2 * (-1 : ℝ) ^ j * (dfactOdd j : ℝ) / (2 : ℝ) ^ j *
        (Real.exp (-(x ^ 2)) * (x ^ (2 * j))⁻¹)) m
  refine ((hasDerivAt_erfcReal x).sub hS).congr_deriv ?_
  simp only [dfactOdd, pow_zero, Nat.mul_zero, Nat.cast_one, inv_one, div_one, mul_one]
  ring

private theorem tendsto_erfcAsymp_atTop (m : ℕ) :
    Filter.Tendsto (erfcAsymp m) Filter.atTop (nhds 0) := by
  have hfn : erfcAsymp m = fun t => ∑ j ∈ Finset.range m,
      (Real.sqrt Real.pi)⁻¹ * ((-1 : ℝ) ^ j * (dfactOdd j : ℝ) / (2 : ℝ) ^ j) *
        (Real.exp (-(t ^ 2)) * (t ^ (2 * j + 1))⁻¹) := by
    ext t; exact erfcAsymp_eq_sum m t
  rw [hfn]
  have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range m, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_finsetSum (Finset.range m) fun j _ => ?_
  have hexp2 : Filter.Tendsto (fun t : ℝ => Real.exp (-(t ^ 2))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hinv : Filter.Tendsto (fun t : ℝ => (t ^ (2 * j + 1))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by omega : 2 * j + 1 ≠ 0))
  have hprod := (hexp2.mul hinv).const_mul ((Real.sqrt Real.pi)⁻¹ * ((-1 : ℝ) ^ j * (dfactOdd j : ℝ) / (2 : ℝ) ^ j))
  simpa using hprod

/-- Even asymptotic truncation is a global LOWER bound: `S_{2k}(x) ≤ erfc(x)` for all `x > 0`. -/
theorem erfcAsymp_even_le (k : ℕ) {x : ℝ} (hx : 0 < x) :
    erfcAsymp (2 * k) x ≤ erfcReal x := by
  let D : ℝ → ℝ := fun t => erfcReal t - erfcAsymp (2 * k) t
  have hDtend : Filter.Tendsto D Filter.atTop (nhds 0) := by
    simpa [D] using tendsto_erfcReal_atTop.sub (tendsto_erfcAsymp_atTop (2 * k))
  have hDanti : ∀ {y : ℝ}, x ≤ y → D y ≤ D x := by
    intro y hy
    have hcont : ContinuousOn (fun t => -D t) (Set.Icc x y) := fun t ht =>
      ((hasDerivAt_erfcReal_sub_asymp (2 * k) (lt_of_lt_of_le hx ht.1)).neg).continuousAt.continuousWithinAt
    have hneg := le_of_hasDerivAt_nonneg hy hcont
      (fun t ht => (hasDerivAt_erfcReal_sub_asymp (2 * k) (lt_trans hx ht.1)).neg)
      (fun t ht => by
        have ht0 : 0 < t := lt_trans hx ht.1
        have h1 : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, two_mul k⟩
        rw [h1, neg_neg]
        have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        have hexp : 0 < Real.exp (-(t ^ 2)) := Real.exp_pos _
        positivity)
    linarith
  have hDnn : 0 ≤ D x := by
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ y in Filter.atTop, D y ≤ D x :=
      (Filter.eventually_ge_atTop x).mono fun _ hy => hDanti hy
    have hlim : (0 : ℝ) ≤ D x := le_of_tendsto hDtend hev
    linarith
  dsimp only [D] at hDnn; linarith

/-- Odd asymptotic truncation is a global UPPER bound: `erfc(x) ≤ S_{2k+1}(x)` for all `x > 0`. -/
theorem erfcReal_le_asymp_odd (k : ℕ) {x : ℝ} (hx : 0 < x) :
    erfcReal x ≤ erfcAsymp (2 * k + 1) x := by
  let D : ℝ → ℝ := fun t => erfcReal t - erfcAsymp (2 * k + 1) t
  have hDtend : Filter.Tendsto D Filter.atTop (nhds 0) := by
    simpa [D] using tendsto_erfcReal_atTop.sub (tendsto_erfcAsymp_atTop (2 * k + 1))
  have hDmono : ∀ {y : ℝ}, x ≤ y → D x ≤ D y := by
    intro y hy
    have hcont : ContinuousOn D (Set.Icc x y) := fun t ht =>
      (hasDerivAt_erfcReal_sub_asymp (2 * k + 1) (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
    exact le_of_hasDerivAt_nonneg hy hcont
      (fun t ht => hasDerivAt_erfcReal_sub_asymp (2 * k + 1) (lt_trans hx ht.1))
      (fun t ht => by
        have ht0 : 0 < t := lt_trans hx ht.1
        have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
        rw [h1]
        have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        have hexp : 0 < Real.exp (-(t ^ 2)) := Real.exp_pos _
        have hpos : 0 < (Real.sqrt Real.pi)⁻¹ * 2 * (dfactOdd (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1) *
            (Real.exp (-(t ^ 2)) * (t ^ (2 * (2 * k + 1)))⁻¹) := by
          have := dfactOdd_pos (2 * k + 1)
          positivity
        have heq : -((Real.sqrt Real.pi)⁻¹ * 2 * (-1 : ℝ) * (dfactOdd (2 * k + 1) : ℝ) /
            (2 : ℝ) ^ (2 * k + 1) * (Real.exp (-(t ^ 2)) * (t ^ (2 * (2 * k + 1)))⁻¹)) =
            (Real.sqrt Real.pi)⁻¹ * 2 * (dfactOdd (2 * k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1) *
              (Real.exp (-(t ^ 2)) * (t ^ (2 * (2 * k + 1)))⁻¹) := by ring
        linarith)
  have hDnp : D x ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hev : ∀ᶠ y in Filter.atTop, D x ≤ D y :=
      (Filter.eventually_ge_atTop x).mono fun _ hy => hDmono hy
    have hlim : D x ≤ 0 := ge_of_tendsto hDtend hev
    linarith
  dsimp only [D] at hDnp; linarith

/-- Mills-ratio upper bound (`m = 1`): `erfc(x) ≤ exp(-x²) / (√π x)` for all `x > 0`. -/
theorem erfcReal_le_mills {x : ℝ} (hx : 0 < x) :
    erfcReal x ≤ Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x) := by
  have h := erfcReal_le_asymp_odd 0 hx
  unfold erfcAsymp erfcAsympPoly at h
  simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    dfactOdd, Nat.cast_one, div_one, mul_one] at h
  have heq : Real.exp (-(x ^ 2)) * (Real.sqrt Real.pi)⁻¹ / x =
      Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x) := by ring
  rwa [heq] at h

/-- Horner tail for `erfcAsympHorner`: `∑_{j=0}^m (-z)^j * (dfactOdd (k + j) / dfactOdd k)`. -/
noncomputable def erfcAsympTail (z : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-z) ^ j * ((dfactOdd (k + j) : ℝ) / (dfactOdd k : ℝ))

private theorem erfcAsympTail_zero_right (z : ℝ) (k : ℕ) : erfcAsympTail z k 0 = 1 := by
  unfold erfcAsympTail
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero]
  exact div_self (Nat.cast_ne_zero.mpr (dfactOdd_pos k).ne')

private theorem erfcAsympTail_zero_left (x : ℝ) (m : ℕ) :
    erfcAsympTail ((2 * x ^ 2)⁻¹) 0 m = erfcAsympPoly (m + 1) x := by
  unfold erfcAsympTail erfcAsympPoly
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [zero_add, dfactOdd, Nat.cast_one, div_one]
  rw [show -((2 * x ^ 2)⁻¹) = (-1 : ℝ) * (2 * x ^ 2)⁻¹ by ring, mul_pow, inv_pow]
  ring

private theorem erfcAsympTail_step (z : ℝ) (k m : ℕ) :
    1 - ((2 * k + 1 : ℝ) * z) * erfcAsympTail z (k + 1) m = erfcAsympTail z k (m + 1) := by
  unfold erfcAsympTail
  have h0 : (-z) ^ 0 * ((dfactOdd (k + 0) : ℝ) / (dfactOdd k : ℝ)) = 1 := by
    simp only [pow_zero, one_mul, add_zero]
    exact div_self (Nat.cast_ne_zero.mpr (dfactOdd_pos k).ne')
  rw [Finset.sum_range_succ' _ (m + 1), h0, Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range (m + 1),
      (2 * k + 1 : ℝ) * z * ((-z) ^ j * ((dfactOdd (k + 1 + j) : ℝ) / (dfactOdd (k + 1) : ℝ))) =
      -∑ j ∈ Finset.range (m + 1),
        (-z) ^ (j + 1) * ((dfactOdd (k + (j + 1)) : ℝ) / (dfactOdd k : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2k1 : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    have hdk : (dfactOdd k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dfactOdd_pos k).ne'
    rw [show k + 1 + j = k + (j + 1) by omega, pow_succ']
    simp only [dfactOdd, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp [h2k1, hdk]
  rw [hsum]; ring

theorem Bmem_erfcAsympHorner {zB : B} {z : ℝ} (hz : Bmem zB z) (k : ℕ) :
    ∀ (m : ℕ) {accB : B}, Bmem accB (erfcAsympTail z k m) →
      Bmem (B.erfcAsympHorner zB k accB) (erfcAsympTail z 0 (k + m)) := by
  induction k with
  | zero => intro m accB hacc; simpa [B.erfcAsympHorner] using hacc
  | succ k ih =>
    intro m accB hacc
    unfold B.erfcAsympHorner; rw [B.withStrict_eq]
    have hcoef : Bmem (B.ofInt (Int.ofNat (Nat.add (Nat.mul 2 k) 1))) (2 * k + 1 : ℝ) := by
      have hc : ((Int.ofNat (Nat.add (Nat.mul 2 k) 1) : ℤ) : ℝ) = (2 * k + 1 : ℝ) := by
        simp only [Int.ofNat_eq_natCast, Nat.add_eq, Nat.mul_eq]; push_cast; ring
      rw [← hc]; exact Bmem_ofInt _
    have hstep : Bmem (B.sub B.one (B.mul (B.mul (B.ofInt (Int.ofNat (Nat.add (Nat.mul 2 k) 1))) zB) accB))
        (erfcAsympTail z k (m + 1)) := by
      rw [← erfcAsympTail_step]; exact Bmem_sub Bmem_one (Bmem_mul (Bmem_mul hcoef hz) hacc)
    have hres := ih (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at hres

/-! ## 4. Soundness of `B.erfc`, `B.erf`, `B.PhiNeg`, and `B.Phi` -/

private theorem erfc_pad2 : (2 : ℝ) * (2 ^ 2) ^ 48 / ((48 : ℕ).factorial : ℝ) ≤ (1 : ℝ) / 2 ^ 96 := by
  norm_num [Nat.factorial]

private theorem erfc_pad3 : (3 : ℝ) * (3 ^ 2) ^ 64 / ((64 : ℕ).factorial : ℝ) ≤ (32 : ℝ) / 2 ^ 96 := by
  norm_num [Nat.factorial]

private theorem erfc_pad92 :
    ((9 / 2 : ℝ)) * ((9 / 2 : ℝ) ^ 2) ^ 96 / ((96 : ℕ).factorial : ℝ) ≤
      ((Nat.shiftLeft 1 34 : ℕ) : ℝ) / 2 ^ 96 := by
  have hsh : Nat.shiftLeft 1 34 = 2 ^ 34 := rfl
  rw [hsh]; norm_num [Nat.factorial]

private theorem erfc_tail9 {x : ℝ} (hx : 9 ≤ x) : erfcReal x ≤ 1 / 2 ^ 96 := by
  have hxpos : 0 < x := by linarith
  have hmills := erfcReal_le_mills hxpos
  have hpi : 1 ≤ Real.sqrt Real.pi * x := by
    have hpi1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
    nlinarith
  have h1 : Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x) ≤ Real.exp (-(x ^ 2)) :=
    div_le_self (Real.exp_pos _).le hpi
  have h2 : Real.exp (-(x ^ 2)) ≤ Real.exp (-67) := Real.exp_le_exp.mpr (by nlinarith)
  exact hmills.trans (h1.trans (h2.trans exp_neg67_le))

theorem Bmem_erfcNonnegPt {p : B} {x : ℝ} (hp : Bmem p x) :
    Bmem (B.erfcNonnegPt p) (erfcReal x) := by
  unfold B.erfcNonnegPt
  cases hnn : B.nonneg p
  · rw [bsel_false]; exact Bmem_false _
  · rw [bsel_true]
    have hx0 : 0 ≤ x := B.nonneg_sound hnn hp
    have h01 : 0 ≤ erfcReal x ∧ erfcReal x ≤ 1 := ⟨erfcReal_nonneg x, erfcReal_le_one hx0⟩
    cases hz : B.exactEq p B.zero
    · rw [bsel_false]
      dsimp only []
      have h2spi : Bmem (B.scalePow2 B.invSqrtPiBall 1) (2 / Real.sqrt Real.pi) := by
        have := Bmem_scalePow2 Bmem_invSqrtPiBall 1
        have he : (Real.sqrt Real.pi)⁻¹ * (2 : ℝ) ^ (1 : Int) = 2 / Real.sqrt Real.pi := by
          norm_num; ring
        rwa [he] at this
      cases h2 : B.le p B.two
      · rw [bsel_false]
        cases h3 : B.le p B.three
        · rw [bsel_false]
          cases h92 : B.le p B.nineHalves
          · rw [bsel_false]
            cases h9 : B.le B.nine p
            · rw [bsel_false]
              cases hpos : B.pos p
              · rw [bsel_false]
                exact Bmem_unitPos_with_ok p.ok h01.1 h01.2
              · rw [bsel_true]
                have hxpos : 0 < x := B.pos_sound hpos hp
                have hp2 : Bmem (B.sq p) (x ^ 2) := Bmem_sq hp
                have h2p2 : Bmem (B.scalePow2 (B.sq p) 1) (2 * x ^ 2) := by
                  have := Bmem_scalePow2 hp2 1
                  have he : x ^ 2 * (2 : ℝ) ^ (1 : Int) = 2 * x ^ 2 := by norm_num; ring
                  rwa [he] at this
                have hzB : Bmem (B.inv (B.scalePow2 (B.sq p) 1)) ((2 * x ^ 2)⁻¹) := Bmem_inv h2p2
                have haLo : Bmem (B.erfcAsympHorner (B.inv (B.scalePow2 (B.sq p) 1)) 15 B.one)
                    (erfcAsympPoly 16 x) := by
                  rw [← erfcAsympTail_zero_left x 15]
                  exact Bmem_erfcAsympHorner hzB 15 0 (by rw [erfcAsympTail_zero_right]; exact Bmem_one)
                have haHi : Bmem (B.erfcAsympHorner (B.inv (B.scalePow2 (B.sq p) 1)) 16 B.one)
                    (erfcAsympPoly 17 x) := by
                  rw [← erfcAsympTail_zero_left x 16]
                  exact Bmem_erfcAsympHorner hzB 16 0 (by rw [erfcAsympTail_zero_right]; exact Bmem_one)
                have hpref : Bmem (B.mul (B.exp (B.neg (B.sq p))) (B.div B.invSqrtPiBall p))
                    (Real.exp (-(x ^ 2)) * ((Real.sqrt Real.pi)⁻¹ / x)) :=
                  Bmem_mul (Bmem_exp (Bmem_neg hp2)) (Bmem_div Bmem_invSqrtPiBall hp)
                have hpref_pos : 0 < Real.exp (-(x ^ 2)) * ((Real.sqrt Real.pi)⁻¹ / x) := by
                  have := Real.sqrt_pos.mpr Real.pi_pos
                  have := Real.exp_pos (-(x ^ 2))
                  positivity
                set prefR := Real.exp (-(x ^ 2)) * ((Real.sqrt Real.pi)⁻¹ / x)
                have hlo : erfcAsympPoly 16 x ≤ erfcReal x / prefR := by
                  rw [le_div_iff₀ hpref_pos]
                  have h := erfcAsymp_even_le 8 hxpos
                  unfold erfcAsymp at h
                  have he : erfcAsympPoly 16 x * prefR =
                      Real.exp (-(x ^ 2)) * (Real.sqrt Real.pi)⁻¹ / x * erfcAsympPoly 16 x := by
                    simp only [prefR]; ring
                  rw [he]; exact h
                have hhi : erfcReal x / prefR ≤ erfcAsympPoly 17 x := by
                  rw [div_le_iff₀ hpref_pos]
                  have h := erfcReal_le_asymp_odd 8 hxpos
                  unfold erfcAsymp at h
                  have he : erfcAsympPoly 17 x * prefR =
                      Real.exp (-(x ^ 2)) * (Real.sqrt Real.pi)⁻¹ / x * erfcAsympPoly 17 x := by
                    simp only [prefR]; ring
                  rw [he]; exact h
                have hhull : Bmem (B.hull
                    (B.erfcAsympHorner (B.inv (B.scalePow2 (B.sq p) 1)) 15 B.one)
                    (B.erfcAsympHorner (B.inv (B.scalePow2 (B.sq p) 1)) 16 B.one)) (erfcReal x / prefR) :=
                  Bmem_hull haLo haHi ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_right _ _)⟩
                have hmul := Bmem_mul hpref hhull
                rw [mul_div_cancel₀ _ hpref_pos.ne'] at hmul
                exact Bmem_inter hmul (Bmem_unitPos h01.1 h01.2)
            · rw [bsel_true]
              intro _
              have hx9 : 9 ≤ x := B.le_sound h9 Bmem_nine hp
              apply Bin_fromNonnegBounds
              · simp; exact h01.1
              · simp only [Nat.cast_one]; exact erfc_tail9 hx9
          · rw [bsel_true]
            have hx92 : x ≤ 9 / 2 := B.le_sound h92 hp Bmem_nineHalves
            have hei := Bmem_erfIntSeries hp hx0 hx92 95 (Nat.shiftLeft 1 34) erfc_pad92
            exact Bmem_inter (Bmem_sub Bmem_one (Bmem_mul h2spi hei)) (Bmem_unitPos h01.1 h01.2)
        · rw [bsel_true]
          have hx3 : x ≤ 3 := B.le_sound h3 hp Bmem_three
          have hei := Bmem_erfIntSeries hp hx0 hx3 63 32 erfc_pad3
          exact Bmem_inter (Bmem_sub Bmem_one (Bmem_mul h2spi hei)) (Bmem_unitPos h01.1 h01.2)
      · rw [bsel_true]
        have hx2 : x ≤ 2 := B.le_sound h2 hp Bmem_two
        have hei := Bmem_erfIntSeries hp hx0 hx2 47 1 (by simpa using erfc_pad2)
        exact Bmem_inter (Bmem_sub Bmem_one (Bmem_mul h2spi hei)) (Bmem_unitPos h01.1 h01.2)
    · rw [bsel_true]
      intro _
      rw [B.exactEq_sound hz hp Bmem_zero, erfcReal_zero]
      have h1 := Bmem_one rfl
      simpa [B.one, Bin, B.mid, B.rad] using h1

private theorem erfcNonnegPt_ok_imp {p : B} (hok : (B.erfcNonnegPt p).ok = true) : p.ok = true := by
  unfold B.erfcNonnegPt at hok
  cases hnn : B.nonneg p
  · rw [hnn, bsel_false] at hok; cases hok
  · exact (band_eq_true_iff.mp hnn).1

private theorem erfcPt_ok_imp {p : B} (hok : (B.erfcPt p).ok = true) : p.ok = true := by
  unfold B.erfcPt at hok
  cases hnn : B.nonneg p
  · rw [hnn, bsel_false] at hok
    cases hnp : B.nonpos p
    · rw [hnp, bsel_false, B.withStrict_eq, B.withStrict_eq] at hok
      have hlo := (band_eq_true_iff.mp hok).1
      have hup := erfcNonnegPt_ok_imp hlo
      rwa [(B.upperBall_spec p).1] at hup
    · exact (band_eq_true_iff.mp (band_eq_true_iff.mp hnp).1).1
  · exact (band_eq_true_iff.mp hnn).1

theorem Bmem_erfcPt {p : B} {x : ℝ} (hp : Bmem p x) :
    Bmem (B.erfcPt p) (erfcReal x) := by
  unfold B.erfcPt
  cases hnn : B.nonneg p
  · rw [bsel_false]
    cases hnp : B.nonpos p
    · rw [bsel_false, B.withStrict_eq, B.withStrict_eq]
      intro hok
      have hp_ok : p.ok = true := by
        have hlo := (band_eq_true_iff.mp hok).1
        have hup := erfcNonnegPt_ok_imp hlo
        rwa [(B.upperBall_spec p).1] at hup
      have hxp := (Bin_iff_Icc p x).mp (hp hp_ok)
      have hlo_b : Bmem (B.erfcNonnegPt p.upperBall) (erfcReal p.ubOf) :=
        Bmem_erfcNonnegPt (Bmem_upperBall_ubOf p)
      have hhi_b : Bmem (B.sub B.two (B.erfcNonnegPt (B.neg p.lowerBall))) (erfcReal p.lbOf) := by
        have h := Bmem_sub Bmem_two (Bmem_erfcNonnegPt (Bmem_neg (Bmem_lowerBall_lbOf p)))
        have heq : 2 - erfcReal (-p.lbOf) = erfcReal p.lbOf := by rw [erfcReal_neg]; ring
        rwa [heq] at h
      have h1 : erfcReal p.ubOf ≤ erfcReal x := antitone_erfcReal hxp.2
      have h2 : erfcReal x ≤ erfcReal p.lbOf := antitone_erfcReal hxp.1
      exact Bmem_hull hlo_b hhi_b ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩ hok
    · rw [bsel_true]
      have h := Bmem_sub Bmem_two (Bmem_erfcNonnegPt (Bmem_neg hp))
      have heq : 2 - erfcReal (-x) = erfcReal x := by rw [erfcReal_neg]; ring
      rwa [heq] at h
  · rw [bsel_true]
    exact Bmem_erfcNonnegPt hp

theorem Bmem_erfc {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.erfc a) (erfcReal x) := by
  unfold B.erfc
  cases hr0 : Nat.beq a.R 0
  · rw [bsel_false, B.withStrict_eq, B.withStrict_eq]
    intro hok
    have ha_ok : a.ok = true := by
      have hlo := (band_eq_true_iff.mp hok).1
      have hup := erfcPt_ok_imp hlo
      rwa [(B.upperBall_spec a).1] at hup
    have hxa := (Bin_iff_Icc a x).mp (ha ha_ok)
    have h1 : erfcReal a.ubOf ≤ erfcReal x := antitone_erfcReal hxa.2
    have h2 : erfcReal x ≤ erfcReal a.lbOf := antitone_erfcReal hxa.1
    exact Bmem_hull (Bmem_erfcPt (Bmem_upperBall_ubOf a)) (Bmem_erfcPt (Bmem_lowerBall_lbOf a))
      ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩ hok
  · rw [bsel_true]
    exact Bmem_erfcPt ha

theorem Bmem_erf {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.erf a) (erfReal x) := by
  unfold B.erf
  rw [erfReal_eq_one_sub_erfcReal]
  exact Bmem_sub Bmem_one (Bmem_erfc ha)

theorem Bmem_PhiNeg {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.PhiNeg a) (PhiNegReal x) := by
  unfold B.PhiNeg PhiNegReal
  have h := Bmem_scalePow2 (Bmem_erfc (Bmem_div ha Bmem_sqrt2Ball)) (-1)
  have heq : erfcReal (x / Real.sqrt 2) * (2 : ℝ) ^ (-1 : Int) = (1 / 2) * erfcReal (x / Real.sqrt 2) := by
    norm_num; ring
  rwa [heq] at h

theorem Bmem_Phi {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.Phi a) (PhiReal x) := by
  unfold B.Phi PhiReal
  have h := Bmem_scalePow2 (Bmem_erfc (Bmem_div (Bmem_neg ha) Bmem_sqrt2Ball)) (-1)
  have heq : erfcReal (-x / Real.sqrt 2) * (2 : ℝ) ^ (-1 : Int) = (1 / 2) * erfcReal (-x / Real.sqrt 2) := by
    norm_num; ring
  rwa [heq] at h

end YuHalf.Cert
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Base97EvalTails`: Pure-`Init` Tail RHS Evaluators (`EP3`, `Weven`, `exp_y`, `erf_lin`)

Pure Lean 4 core (`Init` + `YuHalf.Cert.Ball96` + `YuQ9.Cert.Ball96Ext` only — **ZERO Mathlib
imports**) providing exact rational pair arithmetic and 96-bit outward-rounded `Ball96Ext`
evaluators for all four analytic tail families used in the `q = 9` section certificate:

1. Exact `Int × Nat` rational pair helpers (`qValid`, `qLe`, `qLt`, `qEq`, `qAdd`, `qSub`,
   `qMul`, `qNeg`, `qToB`) and safe `[0, 1]` real power `rpow01Ball`.
2. **Cubic Eaton–Pinelis (`ep3RhsBall`)** matching `YuQ9.Tails.ep3Rhs`.
3. **Even-Degree Spectral Cap (`wevenCapBall`, `wevenRhsBall`, `wevenRow{1,2,3}RhsBall`)**
   matching `YuQ9.Tails.{weven_cap, weven_spectral_row1, weven_spectral_row2, weven_spectral_row3}`.
4. **Low-`β` Exponential Bounds (`expYUpperBall`, `expYLowerBall`)** matching
   `YuQ9.Tails.{exp_y_upper, exp_y_lower_u0, exp_y_zero_alpha}`.
5. **Low-`β` Self-Adjoint `erf` Regression Error (`erfLinErrBall`)** matching
   `YuQ9.Tails.{erf_lin_bound, erf_lin_bound_zero_alpha}` (Frullani shift + panel cover + tail).

Real-number soundness proofs live in `YuQ9/Cert/Base97SoundTails.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Eval

open YuHalf.Cert

/-! ## 1. Exact `Int × Nat` Rational Pair Primitives -/

/-- Exact rational pair `(num, den)` representing `num / den` (valid when `0 < den`). -/
abbrev RatPair := Int × Nat

/-- Exact `a ≤ b` on `Int` using only kernel `Nat.ble`. -/
def intBle (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

/-- Exact `a < b` on `Int` using only kernel `Nat.blt`. -/
def intBlt (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.blt m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.blt n m

/-- Exact `a = b` on `Int` using only kernel `Nat.beq`. -/
def intBeq (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

/-- Positivity of denominator `0 < q.2`. -/
def qValid (q : RatPair) : Bool := Nat.blt 0 q.2

/-- Exact `x ≤ y` on `RatPair` (requires both denominators positive). -/
def qLe (x y : RatPair) : Bool :=
  band (qValid x) (band (qValid y)
    (intBle (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2))))

/-- Exact `x < y` on `RatPair` (requires both denominators positive). -/
def qLt (x y : RatPair) : Bool :=
  band (qValid x) (band (qValid y)
    (intBlt (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2))))

/-- Exact `x = y` on `RatPair` (requires both denominators positive). -/
def qEq (x y : RatPair) : Bool :=
  band (qValid x) (band (qValid y)
    (intBeq (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2))))

/-- Exact rational sum `x + y`. -/
def qAdd (x y : RatPair) : RatPair :=
  (Int.add (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2)), Nat.mul x.2 y.2)

/-- Exact rational difference `x - y`. -/
def qSub (x y : RatPair) : RatPair :=
  (Int.sub (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2)), Nat.mul x.2 y.2)

/-- Exact rational product `x * y`. -/
def qMul (x y : RatPair) : RatPair :=
  (Int.mul x.1 y.1, Nat.mul x.2 y.2)

/-- Exact rational negation `-x`. -/
def qNeg (x : RatPair) : RatPair :=
  (Int.neg x.1, x.2)

/-- Convert a valid `RatPair` to a `Ball96` enclosure (`ok = false` if `den = 0`). -/
def qToB (q : RatPair) : B :=
  bsel (qValid q) (B.ofRat q.1 q.2) ⟨0, 0, false⟩

/-! ## 2. Shared Ball96Ext Helpers -/

/-- Gate a ball `a` by an extra validity flag `cond`. -/
def gateB (cond : Bool) (a : B) : B :=
  bsel cond a ⟨0, 0, false⟩

/-- Exact Stein–Khintchine rational constant `κ = 399 / 500` (`YuQ9.Base97.Stein.kappa`). -/
def kappaB : B := B.ofRat 399 500

/-- Safe `μ ^ e` on `[0, 1]` with `e > 0` (handles boundary endpoints `μ = 0` and `μ = 1`). -/
def rpow01Ball (muB eB : B) : B :=
  bsel (B.exactEq muB B.zero)
    (bsel (B.pos eB) ⟨B.cO, 0, band muB.ok eB.ok⟩ ⟨0, 0, false⟩)
    (bsel (B.exactEq muB B.one)
      ⟨Nat.add B.cO B.cS, 0, band muB.ok eB.ok⟩
      (B.rpow muB eB))

/-- Enclosure of `√(2 π) = √2 · √π`. -/
def sqrt2PiBall : B := B.mul B.sqrt2Ball B.sqrtPiBall

/-- Enclosure of standard normal density `φ(u) = exp(-u² / 2) / √(2 π)`. -/
def stdNormalPdfBall (uB : B) : B :=
  B.div (B.exp (B.scalePow2 (B.neg (B.sq uB)) (-1))) sqrt2PiBall

/-! ## 3. Cubic Eaton–Pinelis RHS Evaluator (`YuQ9.Tails.EP3`) -/

/-- Pure-`Init` `Ball96Ext` evaluator for the symmetric cubic Eaton–Pinelis RHS
`ep3Rhs t V_hi = 2 V_hi √V_hi ((u² + 2) φ(u) - u (u² + 3) Φ(-u))` (`u = t / √V_hi`),
matching `YuQ9.Tails.ep3Rhs` verbatim (with exact `V_hi = 0` branch). -/
def ep3RhsBall (tB vHiB : B) : B :=
  bsel (B.nonneg tB)
    (bsel (B.exactEq vHiB B.zero)
      ⟨B.cO, 0, band tB.ok vHiB.ok⟩
      (bsel (B.pos vHiB)
        (B.withStrict (B.sqrt vHiB) fun sv =>
         B.withStrict (B.div tB sv) fun u =>
         B.withStrict (B.sq u) fun u2 =>
         let phiU := stdNormalPdfBall u
         let tailU := B.PhiNeg u
         let inner := B.sub (B.mul (B.add u2 B.two) phiU)
                            (B.mul (B.mul u (B.add u2 B.three)) tailU)
         B.mul (B.scalePow2 (B.mul vHiB sv) 1) inner)
        ⟨0, 0, false⟩))
    ⟨0, 0, false⟩

/-! ## 4. Even-Degree Spectral Cap Evaluator (`YuQ9.Tails.Weven`) -/

/-- Canonical Peano–Stein–Fejér Khintchine ratio upper bound `α ≥ E[|Y|] / √v`
for `∀ i, |a_i| ≤ B_hi` and `V_lo ≤ v`, clamped to `≤ 1`. -/
def peanoSteinAlphaBall (bHiB vLoB : B) : B :=
  bsel (band (B.nonneg bHiB) (B.pos vLoB))
    (B.withStrict (B.div (B.sq bHiB) vLoB) fun d2 =>
      bsel (B.lt d2 B.one)
        (B.withStrict (B.sqrt (B.sub B.one d2)) fun sq =>
          let coeff := B.sub (B.inv (B.scalePow2 sq 1)) (B.ofRat 1 8)
          let rhs := B.mul B.sqrt2DivPiBall (B.add B.one (B.mul coeff d2))
          B.min B.one rhs)
        ⟨Nat.add B.cO B.cS, 0, band bHiB.ok vLoB.ok⟩)
    ⟨Nat.add B.cO B.cS, 0, band bHiB.ok vLoB.ok⟩

/-- Parametric `W_even(c)` upper-bound evaluator (Theorem 5.5, `YuQ9.Tails.weven_cap`),
taking any valid `σ > 0` and Khintchine ratio upper bound `α ≥ E[|Y|] / √v` (`0 ≤ α`).
Combines the Parseval cap `max 0 (1 - B_lo - V_lo)` with Theorem 5.5 via `B.min`. -/
def wevenCapBall (bLoB bHiB vLoB vHiB sigmaB alphaB : B) : B :=
  let okTriv := band (B.nonneg bLoB) (band (B.le bLoB bHiB) (band (B.nonneg vLoB) (B.le vLoB vHiB)))
  let triv := B.max B.zero (B.sub (B.sub B.one bLoB) vLoB)
  bsel okTriv
    (bsel (band (B.pos bHiB) (band (B.pos sigmaB) (band (B.nonneg alphaB) (B.pos vLoB))))
      (B.withStrict (B.scalePow2 (B.sq alphaB) (-2)) fun vStar =>
       let gMax :=
         bsel (B.le vStar vLoB)
           (B.sub (B.mul alphaB (B.sqrtNonneg vLoB)) vLoB)
           (bsel (B.le vHiB vStar)
             (B.sub (B.mul alphaB (B.sqrtNonneg vHiB)) vHiB)
             vStar)
       let t1 := B.div gMax (B.scalePow2 sigmaB 1)
       let t2 := B.div sigmaB (B.sqrt (B.add (B.sq sigmaB) vLoB))
       let t3 := B.scalePow2 (B.PhiNeg (B.div (B.mul B.halfPiBall sigmaB) bHiB)) 1
       B.min triv (B.add (B.add t1 t2) t3))
      ⟨triv.M, triv.R, band triv.ok (band bHiB.ok (band vHiB.ok (band sigmaB.ok alphaB.ok)))⟩)
    ⟨0, 0, false⟩

/-- Default box-uniform `W_even(c)` upper bound evaluator using `σ = max (1/4) (√V_lo)` and
Peano–Stein–Fejér `α` (`rHiB` validated in `[0, 1]` for downstream spectral rows). -/
def wevenRhsBall (bLoB bHiB vLoB vHiB rHiB : B) : B :=
  let okR := band (B.nonneg rHiB) (B.le rHiB B.one)
  let sigmaB := B.max (B.ofRat 1 4) (B.sqrtNonneg vLoB)
  let alphaB := peanoSteinAlphaBall bHiB vLoB
  gateB okR (wevenCapBall bLoB bHiB vLoB vHiB sigmaB alphaB)

/-- Weven Spectral Row 1 RHS: `r₀⁶ + (r₀⁴ - r₀⁶) W_ev` (`YuQ9.Tails.weven_spectral_row1`). -/
def wevenRow1RhsBall (r0B wevB : B) : B :=
  B.withStrict (B.powNat r0B 4) fun r4 =>
  B.withStrict (B.powNat r0B 6) fun r6 =>
  B.add r6 (B.mul (B.sub r4 r6) wevB)

/-- Weven Spectral Row 2 RHS: `r₀³ + (r₀² - r₀³) W_ev` (`YuQ9.Tails.weven_spectral_row2`). -/
def wevenRow2RhsBall (r0B wevB : B) : B :=
  B.withStrict (B.sq r0B) fun r2 =>
  B.withStrict (B.powNat r0B 3) fun r3 =>
  B.add r3 (B.mul (B.sub r2 r3) wevB)

/-- Weven Spectral Row 3 RHS: `(r₀⁴ - r₀⁵) W_ev` (`YuQ9.Tails.weven_spectral_row3`). -/
def wevenRow3RhsBall (r0B wevB : B) : B :=
  B.withStrict (B.powNat r0B 4) fun r4 =>
  B.withStrict (B.powNat r0B 5) fun r5 =>
  B.mul (B.sub r4 r5) wevB

/-! ## 5. Low-`β` Exponential Bounds (`YuQ9.Tails.LowBeta`, Part 1) -/

/-- Upper bound on `E[exp(-g Y²)]` matching `YuQ9.Tails.exp_y_upper` and `exp_y_zero_alpha`:
`min 1 (1 / √(1 + 2 g V_lo) + erfc(π / (4 α √g)))` (and exact `α = 0` branch). -/
def expYUpperBall (gB alphaB vLoB : B) : B :=
  let okDom := band (B.pos gB) (B.nonneg vLoB)
  bsel okDom
    (B.withStrict (B.inv (B.sqrt (B.add B.one (B.scalePow2 (B.mul gB vLoB) 1)))) fun main =>
      bsel (B.exactEq alphaB B.zero)
        (B.min B.one ⟨main.M, main.R, band main.ok alphaB.ok⟩)
        (bsel (B.pos alphaB)
          (let tail := B.erfc (B.div B.piBall (B.scalePow2 (B.mul alphaB (B.sqrt gB)) 2))
           B.min B.one (B.add main tail))
          ⟨0, 0, false⟩))
    ⟨0, 0, false⟩

/-- Canonical constant `c₀(5/4) = (-ln(cos(5/4)) - (5/4)² / 2) / (5/4)⁴` for `exp_y_lower_u0`. -/
def expYC0Ball : B :=
  let u0 := B.ofRat 5 4
  B.div (B.sub (B.neg (B.log (B.cos u0))) (B.scalePow2 (B.sq u0) (-1))) (B.powNat u0 4)

/-- Lower bound on `E[exp(-g Y²)]` matching `YuQ9.Tails.exp_y_lower_u0` and `exp_y_zero_alpha`:
`max 0 (1 / √(1 + 2 g V_hi) - 3 c₀ α² (2 g)² h_max - 2 erfc((5/4) / (2 α √g)))`. -/
def expYLowerBall (gB alphaB vLoB vHiB : B) : B :=
  let okDom := band (B.pos gB) (band (B.nonneg vLoB) (B.le vLoB vHiB))
  bsel okDom
    (B.withStrict (B.inv (B.sqrt (B.add B.one (B.scalePow2 (B.mul gB vHiB) 1)))) fun main =>
      bsel (B.exactEq alphaB B.zero)
        (B.max B.zero ⟨main.M, main.R, band main.ok (band alphaB.ok vLoB.ok)⟩)
        (bsel (B.pos alphaB)
          (B.withStrict (B.min vHiB (B.max vLoB (B.inv (B.mul B.three gB)))) fun vPk =>
           B.withStrict (B.add B.one (B.scalePow2 (B.mul gB vPk) 1)) fun dPk =>
           let hMax := B.div vPk (B.mul (B.sq dPk) (B.sqrt dPk))
           let corr := B.mul (B.mul (B.mul B.three expYC0Ball) (B.sq alphaB))
                             (B.mul (B.sq (B.scalePow2 gB 1)) hMax)
           let tail := B.scalePow2
             (B.erfc (B.div (B.ofRat 5 4) (B.scalePow2 (B.mul alphaB (B.sqrt gB)) 1))) 1
           B.max B.zero (B.sub (B.sub main corr) tail))
          ⟨0, 0, false⟩))
    ⟨0, 0, false⟩

/-! ## 6. Low-`β` Self-Adjoint `erf` Regression Error (`YuQ9.Tails.LowBeta`, Part 2) -/

/-- Matched Gaussian scale squared `γ²(β₀, r, v) = β₀² r² / (1 + 2 β₀² (1 - r²) v)`. -/
def gammaSqBall (beta0B rB vB : B) : B :=
  B.withStrict (B.sq beta0B) fun b2 =>
  B.withStrict (B.sq rB) fun r2 =>
  B.div (B.mul b2 r2) (B.add B.one (B.scalePow2 (B.mul (B.mul b2 (B.sub B.one r2)) vB) 1))

/-- Geometric-mean matched `erf` scale `β_* = (γ_min² γ_max²)^{1/4}`. -/
def betaStarBall (beta0B rLoB rHiB vLoB vHiB : B) : B :=
  B.sqrt (B.sqrt (B.mul (gammaSqBall beta0B rLoB vHiB) (gammaSqBall beta0B rHiB vLoB)))

/-- Plain Frullani shift error `ln(γ_max² / γ_min²) / (2 π)`. -/
def erfShiftPlainBall (beta0B rLoB rHiB vLoB vHiB : B) : B :=
  let gMin2 := gammaSqBall beta0B rLoB vHiB
  let gMax2 := gammaSqBall beta0B rHiB vLoB
  B.div (B.log (B.div gMax2 gMin2)) B.twoPiBall

/-- Refined Frullani shift error using `‖sin(w Y)‖₂ ≤ 1 / √2` on `w ≤ π / (4 α)`. -/
def erfShiftRefinedBall (beta0B rLoB rHiB vLoB vHiB alphaB : B) : B :=
  B.withStrict (gammaSqBall beta0B rLoB vHiB) fun gMin2 =>
  B.withStrict (gammaSqBall beta0B rHiB vLoB) fun gMax2 =>
  B.withStrict (B.div B.piBall (B.scalePow2 alphaB 2)) fun omS =>
  B.withStrict (B.div (B.sq omS) (B.scalePow2 gMax2 2)) fun a0Om2 =>
  B.withStrict (B.inv B.sqrt2Ball) fun invS2 =>
  let t1 := B.div (B.log (B.div gMax2 gMin2)) (B.mul (B.scalePow2 B.sqrt2Ball 1) B.piBall)
  let t2 := B.mul (B.sub B.one invS2) (B.div (B.exp (B.neg a0Om2)) (B.mul B.piBall a0Om2))
  B.add t1 t2

/-- Combined Frullani shift error `min(erfShiftPlain, erfShiftRefined)`. -/
def erfShiftBall (beta0B rLoB rHiB vLoB vHiB alphaB : B) : B :=
  B.min (erfShiftPlainBall beta0B rLoB rHiB vLoB vHiB)
        (erfShiftRefinedBall beta0B rLoB rHiB vLoB vHiB alphaB)

/-- Single panel upper bound matching `YuQ9.Tails.erfPanelTerm` on `[wa, wb]`.
When `isPosWa = true` (`0 < wa`) and `2 x₄ + E_A ≥ 25`, directly uses the trivial cap `2 / wa`
to avoid `exp` overflow while remaining an exact upper bound on `min(2 / wa, √rad)`. -/
def erfPanelTermBall (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB : B)
    (isPosWa : Bool) : B :=
  B.withStrict (B.sq beta0B) fun b2 =>
  B.withStrict (B.sq alphaB) fun a2 =>
  B.withStrict (B.sq a2) fun a4 =>
  B.withStrict (B.sq wbB) fun wb2 =>
  B.withStrict (B.mul (B.mul vHiB a2) (B.mul wb2 wbB)) fun s4w =>
  B.withStrict (B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) wbB) fun x4 =>
  B.withStrict (B.mul (B.mul (B.mul kaB vHiB) a4) (B.powNat wb2 3)) fun ea =>
  B.withStrict (B.exp (B.neg (B.div (B.sq waB) (B.scalePow2 b2 2)))) fun gw =>
  B.withStrict (B.sub wbB waB) fun dw =>
  let ratio :=
    bsel (band isPosWa (B.le (B.ofInt 25) (B.add (B.scalePow2 x4 1) ea)))
      (B.div B.two waB)
      (B.withStrict (B.exp x4) fun ex4 =>
       B.withStrict (B.mul (B.mul vHiB a4) (B.sq wb2)) fun va4w4 =>
       let t1 := B.sq (B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) ex4)
       let t2 := B.mul (B.exp (B.add (B.scalePow2 x4 1) ea)) (B.mul kaB va4w4)
       let t3 := B.mul (B.scalePow2 ex4 1) (B.mul kbB va4w4)
       let e0 := B.exp (B.neg (B.mul (B.mul omMinB vLoB) (B.sq waB)))
       let sqRad := B.sqrtNonneg (B.mul e0 (B.add (B.add t1 t2) t3))
       bsel isPosWa (B.min (B.div B.two waB) sqRad) sqRad)
  B.mul (B.mul gw dw) ratio

/-- Accumulate `erfPanelTermBall` over `k = 0 .. rem - 1` of the uniform `n`-panel partition
of `[0, W₁]` (`wa_k = (k / n) W₁`, `wb_k = ((k + 1) / n) W₁`). -/
def erfDiscUniformAux (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB : B) :
    Nat → B → B
  | 0, acc => acc
  | Nat.succ k, acc =>
    let waB := B.mul (B.ofInt (Int.ofNat k)) stepB
    let wbB := B.mul (B.ofInt (Int.ofNat (Nat.add k 1))) stepB
    let isPosWa := Nat.blt 0 k
    B.withStrict (erfPanelTermBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB isPosWa)
      fun term =>
      B.withStrict (B.add acc term) fun acc' =>
      erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB k acc'

/-- Total uniform `n`-panel discretization error `(2 / π) ∑_{k=0}^{n-1} erfPanelTerm`. -/
def erfDiscUniformBall (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B : B)
    (nPanels : Nat) : B :=
  bsel (Nat.blt 0 nPanels)
    (B.withStrict (B.div w1B (B.ofInt (Int.ofNat nPanels))) fun stepB =>
     let sumB := erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB nPanels B.zero
     B.mul (B.div B.two B.piBall) sumB)
    ⟨0, 0, false⟩

/-- High-frequency tail error `(8 β₀² / (π Ω_cut²)) exp(-Ω_cut² / (4 β₀²))`
matching `YuQ9.Tails.erfTailBound`. -/
def erfTailBall (beta0B omCutB : B) : B :=
  B.withStrict (B.sq beta0B) fun b2 =>
  B.withStrict (B.sq omCutB) fun w2 =>
  B.mul (B.div (B.scalePow2 b2 3) (B.mul B.piBall w2))
        (B.exp (B.neg (B.div w2 (B.scalePow2 b2 2))))

/-- Uniform `r ∈ [r_lo, r_hi]` remainder constants `(cA4Max, KA, KB)` and validity flag
matching all hypotheses of `YuQ9.Tails.erf_lin_bound`. -/
def erfLinUniformConsts (rLoB rHiB u1B : B) : Bool × B × B × B :=
  let rIv := B.hull rLoB rHiB
  let r2Iv := B.sq rIv
  let omIv := B.sub B.one r2Iv
  let u12 := B.sq u1B
  let okU1 := band (B.pos u1B) (B.pos (B.sub B.one (B.div u12 B.three)))
  let poly6 := B.add B.one (B.add (B.mul (B.ofInt 10) r2Iv) (B.mul B.five (B.sq r2Iv)))
  let okA46 := B.le (B.mul poly6 u12) (B.mul (B.ofInt 30) (B.add B.one (B.mul B.three r2Iv)))
  let a2Iv := B.scalePow2 omIv (-1)
  let yIv := B.mul a2Iv u12
  let okY := B.lt yIv B.one
  let cA4Iv := B.div (B.mul omIv (B.sub (B.mul B.three r2Iv) B.one)) B.six
  let cA4MaxB := cA4Iv.absMax
  let kaIv := B.sub
    (B.add (B.mul omIv (B.sub (B.div u12 (B.ofInt 315)) (B.ofRat 2 45)))
           (B.div (B.sq omIv) B.three))
    (B.mul (B.div (B.powNat omIv 3) B.three) (B.powNat (B.sub B.one (B.div u12 B.three)) 3))
  let kaMaxB := B.max B.zero kaIv.upperBall
  let a4Iv := B.div (B.mul omIv (B.add B.one (B.mul B.three r2Iv))) (B.ofInt 24)
  let a6Iv := B.div (B.mul omIv poly6) (B.ofInt 720)
  let kbIv := B.add
    (B.add
      (B.add (B.sub a6Iv (B.mul a2Iv a4Iv))
             (B.mul (B.scalePow2 (B.add (B.sq a4Iv) (B.scalePow2 (B.mul a2Iv a6Iv) 1)) (-1)) u12))
      (B.mul (B.scalePow2 (B.sq a6Iv) (-1)) (B.powNat u12 3)))
    (B.div (B.powNat a2Iv 3) (B.mul B.three (B.sub B.one yIv)))
  let kbMaxB := B.max B.zero kbIv.upperBall
  let okAll := band okU1 (band okA46 (band okY (band cA4MaxB.ok (band kaMaxB.ok kbMaxB.ok))))
  (okAll, cA4MaxB, kaMaxB, kbMaxB)

/-- Full certified `Ball96Ext` upper bound for `|E[T_r c · erf(β₀ Y) - c · erf(β_* Y)]|`
matching `YuQ9.Tails.erf_lin_bound` and `erf_lin_bound_zero_alpha` verbatim
(Frullani shift + uniform `nPanels`-panel discretization + high-frequency tail). -/
def erfLinErrBall (beta0B rLoB rHiB bLoB alphaB vLoB vHiB : B)
    (u1B : B := B.ofRat 11 10) (nPanels : Nat := 32) : B :=
  let okBase := band (B.pos beta0B)
    (band (B.pos rLoB)
      (band (B.le rLoB rHiB)
        (band (B.lt rHiB B.one)
          (band (B.le bLoB B.one)
            (band (B.nonneg vLoB) (B.le vLoB vHiB))))))
  bsel okBase
    (B.withStrict (B.sqrtNonneg (B.sub B.one bLoB)) fun cNorm =>
      bsel (B.exactEq alphaB B.zero)
        (B.mul cNorm (B.mul (B.inv B.sqrt2Ball) (erfShiftPlainBall beta0B rLoB rHiB vLoB vHiB)))
        (bsel (B.pos alphaB)
          (match erfLinUniformConsts rLoB rHiB u1B with
           | (okC, cA4MaxB, kaB, kbB) =>
             bsel okC
               (B.withStrict (B.div u1B alphaB) fun w1B =>
                B.withStrict (B.sub B.one (B.sq rHiB)) fun omMinB =>
                B.withStrict (erfShiftBall beta0B rLoB rHiB vLoB vHiB alphaB) fun eShift =>
                B.withStrict (erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels) fun eDisc =>
                B.withStrict (erfTailBall beta0B w1B) fun eTail =>
                B.mul cNorm (B.add (B.add eShift eDisc) eTail))
               ⟨0, 0, false⟩)
          ⟨0, 0, false⟩))
    ⟨0, 0, false⟩

end YuQ9.Cert.Base97Eval
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Base97EvalRows`: Pure-`Init` Base97 Exclusions, Row Polynomials, and RHS Evaluators

Pure Lean 4 core (`Init` + `YuHalf.Cert.Ball96` + `YuQ9.Cert.Ball96Ext` + `YuQ9.Cert.Base97EvalTails`
only — **ZERO Mathlib imports**) implementing `BoxParams`, all 6 non-Fourier exclusions,
separable affine-coupled row polynomials (`h₀..h₄`, active rows `0..114`), and row RHS evaluators.
Re-exported by `YuQ9.Cert.Base97Eval`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Eval

open YuHalf.Cert

/-- Kernel-fast Boolean negation. -/
def bnot (x : Bool) : Bool := bsel x false true

/-! ## 1. Box Parameters, Canonical Tangents, and Certified Stein Minorants -/

/-- Exact rational box `[rLo, rHi] × [bLo, bHi] × [vLo, vHi]` with upper anchor `r0`,
precomputed `Ball96` enclosures, and `W₁` range guards. -/
structure BoxParams where
  rLo : RatPair
  rHi : RatPair
  r0  : RatPair
  bLo : RatPair
  bHi : RatPair
  vLo : RatPair
  vHi : RatPair
  rLoB : B
  rHiB : B
  r0B  : B
  bLoB : B
  bHiB : B
  vLoB : B
  vHiB : B
  allowW1Range : Bool := true
  allowW1Ge25  : Bool := true

namespace BoxParams

/-- Build `BoxParams` from exact rational endpoints, computing all `Ball96` balls via `qToB`. -/
def mkExact (rLo rHi r0 bLo bHi vLo vHi : RatPair)
    (allowW1Range : Bool := true) (allowW1Ge25 : Bool := true) : BoxParams :=
  { rLo, rHi, r0, bLo, bHi, vLo, vHi
    rLoB := qToB rLo, rHiB := qToB rHi, r0B := qToB r0
    bLoB := qToB bLo, bHiB := qToB bHi
    vLoB := qToB vLo, vHiB := qToB vHi
    allowW1Range, allowW1Ge25 }

/-- Build `BoxParams` with default upper anchor `r0 := rHi`. -/
def mkDefault (rLo rHi bLo bHi vLo vHi : RatPair)
    (allowW1Range : Bool := true) (allowW1Ge25 : Bool := true) : BoxParams :=
  mkExact rLo rHi rHi bLo bHi vLo vHi allowW1Range allowW1Ge25

/-- Rational ordering and domain check:
`0 ≤ rLo ≤ rHi ≤ r0 ≤ 1`, `0 ≤ bLo ≤ bHi ≤ 1`, `0 ≤ vLo ≤ vHi ≤ 1`, and all balls `ok`. -/
def valid (bp : BoxParams) : Bool :=
  band (qLe (0, 1) bp.rLo)
  (band (qLe bp.rLo bp.rHi)
  (band (qLe bp.rHi bp.r0)
  (band (qLe bp.r0 (1, 1))
  (band (qLe (0, 1) bp.bLo)
  (band (qLe bp.bLo bp.bHi)
  (band (qLe bp.bHi (1, 1))
  (band (qLe (0, 1) bp.vLo)
  (band (qLe bp.vLo bp.vHi)
  (band (qLe bp.vHi (1, 1))
  (band bp.rLoB.ok (band bp.rHiB.ok (band bp.r0B.ok
  (band bp.bLoB.ok (band bp.bHiB.ok (band bp.vLoB.ok bp.vHiB.ok)))))))))))))))

/-- Interval hull `[rLo, rHi]` in `Ball96`. -/
def rIvB (bp : BoxParams) : B := B.hull bp.rLoB bp.rHiB

end BoxParams

/-- Canonical 7 rational Khintchine tangent points `TS` matching `YuQ9.Base97.Rows.TS_val`. -/
def tsRat : Nat → RatPair
  | 0 => (5, 8)
  | 1 => (7, 10)
  | 2 => (3, 4)
  | 3 => (4, 5)
  | 4 => (17, 20)
  | 5 => (9, 10)
  | _ => (19, 20)

/-- `Ball96` enclosure of `TS[j]`. -/
def tsB (j : Nat) : B := qToB (tsRat j)

/-- Scale `10^{12}` for the 5 certified Stein-kernel quartic minorants (`SteinCert.S12`). -/
def steinS12 : Nat := 1000000000000

/-- The 5 certified Stein-kernel minorants `(a12, b12, c12, d12)` (`SteinCert.minorant0..4`). -/
def steinMinorant : Nat → Nat × Nat × Nat × Nat
  | 0 => (1620921068920, 1962609121626, 722953396459, 30875290995)
  | 1 => (1549469732542, 1782976197519, 611725571318, 22025384679)
  | 2 => (1491735769901, 1645193723073, 529540197064, 16271179549)
  | 3 => (1347910613635, 1320889820058, 344875100254, 6214575320)
  | _ => (1044759480500, 675324120114, 0, 0)

/-- Evaluate `minorantMomentLB j M δbar2` in `Ball96`. -/
def steinMinorantLBB (j : Nat) (mB dbar2B : B) : B :=
  let (a12, b12, c12, d12) := steinMinorant j
  let num := B.sub (B.add (B.sub (B.ofInt (Int.ofNat a12))
                                 (B.mul (B.ofInt (Int.ofNat b12)) mB))
                          (B.mul (B.ofInt (Int.ofNat c12)) (B.sub B.one dbar2B)))
                   (B.mul B.three (B.ofInt (Int.ofNat d12)))
  B.div num (B.ofInt (Int.ofNat steinS12))

/-- Evaluate `steinBootI M δbar2` in `Ball96` matching `YuQ9.Base97.Stein.steinBootI`. -/
def steinBootIB (mB dbar2B : B) : B :=
  let m0 := steinMinorantLBB 0 mB dbar2B
  let m1 := steinMinorantLBB 1 mB dbar2B
  let m2 := steinMinorantLBB 2 mB dbar2B
  let m3 := steinMinorantLBB 3 mB dbar2B
  let m4 := steinMinorantLBB 4 mB dbar2B
  B.min (B.ofRat 3 4)
    (B.max (B.ofRat 3 8) (B.max m0 (B.max m1 (B.max m2 (B.max m3 m4)))))

/-- Lower bound `w_min` on `β² + v`: `max(2/5, B_lo² + V_lo)` when `allowW1Ge25 = true`,
and `B_lo² + V_lo` unconditionally otherwise. -/
def boxWMinB (bp : BoxParams) : B :=
  let wLo := B.add (B.sq bp.bLoB) bp.vLoB
  bsel bp.allowW1Ge25 (B.max (B.ofRat 2 5) wLo) wLo

/-- Always-`2/5`-clamped `w_min = max(2/5, B_lo² + V_lo)` for Rows `76..96`. -/
def rowWMinB (bp : BoxParams) : B :=
  B.max (B.ofRat 2 5) (B.add (B.sq bp.bLoB) bp.vLoB)

/-- `C₀ = 1 / √(1 - B_hi² / w_min)` gated by `B_hi² < w_min`. -/
def khintchineC0B (bHi2B wMinB : B) : B :=
  gateB (B.lt bHi2B wMinB)
    (B.inv (B.sqrt (B.sub B.one (B.div bHi2B wMinB))))

/-- Refined Khintchine cap `κ (C₀ / 2 - 1 / 8)`. -/
def khintchineRefCapB (c0B : B) : B :=
  B.mul kappaB (B.sub (B.scalePow2 c0B (-1)) (B.ofRat 1 8))

/-- Stein97 bootstrap cap `κ (C₀ / 2 - I / 3)`. -/
def khintchineSteinCapB (bHi2B wMinB c0B : B) : B :=
  B.withStrict (B.div bHi2B wMinB) fun dbar2 =>
  B.withStrict (B.min B.one (B.mul kappaB
    (B.add B.one (B.mul (B.sub (B.scalePow2 c0B (-1)) (B.ofRat 1 8)) dbar2)))) fun mB =>
  B.withStrict (steinBootIB mB dbar2) fun iB =>
  B.mul kappaB (B.sub (B.scalePow2 c0B (-1)) (B.div iB B.three))

/-! ## 2. Six Non-Fourier Box Exclusion Checkers -/

/-- Exclusion (1) `w1_range`: excludes a box if `B_lo² + V_lo > 29/32` (when `allowW1Range`)
or `B_hi² + V_hi < 2/5` (when `allowW1Ge25`). -/
def exclW1RangeOK (bp : BoxParams) : Bool :=
  band bp.valid
    (bor (band bp.allowW1Range (qLt (29, 32) (qAdd (qMul bp.bLo bp.bLo) bp.vLo)))
         (band bp.allowW1Ge25  (qLt (qAdd (qMul bp.bHi bp.bHi) bp.vHi) (2, 5))))

/-- Exclusion (1b) `w1_gt_2_5` (Claim 4 mid subcover where `W₁ ≤ 2/5`):
excludes a box if `B_lo² + V_lo > 2/5`. -/
def exclW1Gt25OK (bp : BoxParams) : Bool :=
  band bp.valid (qLt (2, 5) (qAdd (qMul bp.bLo bp.bLo) bp.vLo))

/-- Exclusion (2) `source_parseval`: excludes a box if `B_lo + V_lo > 1`. -/
def exclSourceParsevalOK (bp : BoxParams) : Bool :=
  band bp.valid (qLt (1, 1) (qAdd bp.bLo bp.vLo))

/-- Exclusion (3) `island_khintchine`: unconditional Khintchine exclusion (`Rows.excl_island_khintchine`). -/
def exclIslandKhintchineOK (bp : BoxParams) : Bool :=
  band bp.valid
    (B.withStrict (B.add (B.sq bp.bLoB) bp.vLoB) fun wLo =>
     B.withStrict (B.sq bp.bHiB) fun bHi2 =>
     band (B.lt bHi2 wLo)
       (B.withStrict (B.sqrt wLo) fun s =>
        B.withStrict (B.sqrt (B.mul wLo (B.sub wLo bHi2))) fun den =>
        band (B.pos den)
          (B.lt (B.mul kappaB (B.add B.one (B.div bHi2 den))) s)))

/-- Helper: check tangent exclusion `s³ / 2 < A V_lo + min(D B_lo², D B_hi²)` at a given `sB`. -/
def exclTangentAtOK (bLo2B bHi2B vLoB capB sB : B) : Bool :=
  B.withStrict (B.sub (B.mul (B.ofRat 3 2) sB) kappaB) fun aB =>
  B.withStrict (B.sub aB capB) fun dB =>
  band (B.nonneg sB)
    (band (B.nonneg aB)
      (B.lt (B.scalePow2 (B.powNat sB 3) (-1))
        (B.add (B.mul aB vLoB) (B.min (B.mul dB bLo2B) (B.mul dB bHi2B)))))

/-- Check tangent exclusion across all 7 canonical `TS` tangent points. -/
def exclTangentTSOK (bLo2B bHi2B vLoB capB : B) : Bool :=
  bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 0))
  (bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 1))
  (bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 2))
  (bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 3))
  (bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 4))
  (bor (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 5))
       (exclTangentAtOK bLo2B bHi2B vLoB capB (tsB 6)))))))

/-- Exclusion (4) `refined` (`Rows.excl_refined`, using `w_min = boxWMinB bp`). -/
def exclRefinedOK (bp : BoxParams) : Bool :=
  band bp.valid
    (B.withStrict (boxWMinB bp) fun wMin =>
     B.withStrict (B.sq bp.bHiB) fun bHi2 =>
     band (B.lt bHi2 wMin)
       (B.withStrict (khintchineC0B bHi2 wMin) fun c0 =>
        B.withStrict (khintchineRefCapB c0) fun cap =>
        exclTangentTSOK (B.sq bp.bLoB) bHi2 bp.vLoB cap))

/-- Exclusion (5) `stein97` (`Rows.excl_stein97`, using `w_min = boxWMinB bp`). -/
def exclStein97OK (bp : BoxParams) : Bool :=
  band bp.valid
    (B.withStrict (boxWMinB bp) fun wMin =>
     B.withStrict (B.sq bp.bHiB) fun bHi2 =>
     band (B.lt bHi2 wMin)
       (B.withStrict (khintchineC0B bHi2 wMin) fun c0 =>
        B.withStrict (khintchineSteinCapB bHi2 wMin c0) fun cap =>
        exclTangentTSOK (B.sq bp.bLoB) bHi2 bp.vLoB cap))

/-! ## 3. Separable Affine-Coupled Row Polynomial Representation & Row Guards -/

/-- The 3 discrete source states `(c, d) ∈ {(-1, 0), (0, 1), (+1, 0)}`. -/
inductive SrcState : Type
  | neg1
  | zero
  | pos1
  deriving DecidableEq, Repr

/-- Source value `c ∈ {-1, 0, +1}` in `Ball96`. -/
def SrcState.cB : SrcState → B
  | .neg1 => B.negOne
  | .zero => B.zero
  | .pos1 => B.one

/-- Source indicator `d = 1 - c² ∈ {0, 1}` in `Ball96`. -/
def SrcState.dB : SrcState → B
  | .neg1 => B.zero
  | .zero => B.one
  | .pos1 => B.zero

/-- Separable affine-coupled row polynomial for a fixed source state `c ∈ {-1, 0, +1}`:
`P_c(a, b, y) = F_c(a, b) + a * A_c(y) + b * B_c(y) + C_c(y)
                - wU * (√u₁ + √u₂)/2 - wB * √b - wOB * √(1 - b) - wV * (√v₁ + √v₂)/2`. -/
structure SepRowPoly where
  polyF : List (Nat × Nat × B)
  polyA : List B
  polyB : List B
  polyC : List B
  wU    : B := B.zero
  wB    : B := B.zero
  wOB   : B := B.zero
  wV    : B := B.zero

namespace SepRowPoly

/-- Zero row polynomial. -/
def zero : SepRowPoly := ⟨[], [], [], [], B.zero, B.zero, B.zero, B.zero⟩

/-- Invalid row polynomial (marks every `evalB` result `ok = false`). -/
def invalid : SepRowPoly :=
  let bad : B := ⟨0, 0, false⟩
  ⟨[], [], [], [bad], B.zero, B.zero, B.zero, B.zero⟩

/-- Evaluate a univariate ascending-power list `∑ k, coeff_k * y^k` via Horner's rule in `B`. -/
def evalUniB : List B → B → B
  | [], _ => B.zero
  | c :: cs, yB => B.add c (B.mul yB (evalUniB cs yB))

/-- Evaluate a bivariate monomial list `∑ (i, j, c), c * a^i * b^j` in `B`. -/
def evalBiB : List (Nat × Nat × B) → B → B → B
  | [], _, _ => B.zero
  | (i, j, c) :: rest, aB, bB =>
    B.add (B.mul c (B.mul (B.powNat aB i) (B.powNat bB j))) (evalBiB rest aB bB)

/-- Evaluate `SepRowPoly` at `(aB, bB, yB)` in `Ball96`. -/
def evalB (p : SepRowPoly) (aB bB yB : B) : B :=
  let polyPart :=
    B.add (B.add (evalBiB p.polyF aB bB) (B.mul aB (evalUniB p.polyA yB)))
          (B.add (B.mul bB (evalUniB p.polyB yB)) (evalUniB p.polyC yB))
  let radU := bsel (B.exactEq p.wU B.zero) B.zero
    (let u1 := B.scalePow2 (B.add (B.sub B.one bB) aB) (-1)
     let u2 := B.scalePow2 (B.sub (B.sub B.one bB) aB) (-1)
     B.mul p.wU (B.scalePow2 (B.add (B.sqrtNonneg u1) (B.sqrtNonneg u2)) (-1)))
  let radB := bsel (B.exactEq p.wB B.zero) B.zero (B.mul p.wB (B.sqrtNonneg bB))
  let radOB := bsel (B.exactEq p.wOB B.zero) B.zero (B.mul p.wOB (B.sqrtNonneg (B.sub B.one bB)))
  let radV := bsel (B.exactEq p.wV B.zero) B.zero
    (let v1 := B.scalePow2 (B.add (B.add B.one bB) aB) (-1)
     let v2 := B.scalePow2 (B.sub (B.add B.one bB) aB) (-1)
     B.mul p.wV (B.scalePow2 (B.add (B.sqrtNonneg v1) (B.sqrtNonneg v2)) (-1)))
  B.sub polyPart (B.add (B.add radU radB) (B.add radOB radV))

end SepRowPoly

/-- Hard-banned slots: biased/balanced Hellinger (`38, 39, 67`), banked Q7 (`68`),
affine Khintchine (`69..75`), banked Q8 (`97`). -/
def isBannedRow (idx : Nat) : Bool :=
  bor (Nat.beq idx 38)
  (bor (Nat.beq idx 39)
  (bor (band (Nat.ble 67 idx) (Nat.ble idx 75))
       (Nat.beq idx 97)))

/-- Active Base97 / HC / RHC row indices (`0..37, 40..66, 76..96, 99..114`),
hard-rejecting banned slots and Fourier slot `98`. -/
def isActiveBase97Row (idx : Nat) : Bool :=
  band (Nat.ble idx 114) (band (bnot (isBannedRow idx)) (bnot (Nat.beq idx 98)))

/-- Whether row `idx` is active AND permitted under the box's `W₁` range flags. -/
def isRowAllowed (bp : BoxParams) (idx : Nat) : Bool :=
  band (isActiveBase97Row idx)
    (bsel (Nat.beq idx 5) bp.allowW1Range
      (bsel (bor (Nat.beq idx 6) (band (Nat.ble 76 idx) (Nat.ble idx 96)))
        bp.allowW1Ge25 true))

/-! ## 4. Shared Row Constants & Exact Binomial Expansions for HC Rows -/

/-- Exact odd double factorial `(2 j - 1)!!` for `j = 0..6`. -/
def dfactOddNat : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 15
  | 4 => 105
  | 5 => 945
  | 6 => 10395
  | n + 1 => Nat.mul (Nat.add (Nat.mul 2 n) 1) (dfactOddNat n)

/-- Small binomial coefficient `C(n, k)` (kernel-fast for `n ≤ 10`). -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => Nat.add (chooseNat n k) (chooseNat n (k + 1))

/-- Upper secant `(secSlope, secInt)` of `v ↦ v^j` on `[V_lo, V_hi]` matching `CoreRows.secSlope/secInt`. -/
def secPowB (bp : BoxParams) (j : Nat) : B × B :=
  bsel (qEq bp.vLo bp.vHi)
    (B.mul (B.ofInt (Int.ofNat j)) (B.powNat bp.vLoB (Nat.sub j 1)),
     B.mul (B.ofInt (Int.sub 1 (Int.ofNat j))) (B.powNat bp.vLoB j))
    (B.withStrict (B.powNat bp.vLoB j) fun vloJ =>
     B.withStrict (B.div (B.sub (B.powNat bp.vHiB j) vloJ) (B.sub bp.vHiB bp.vLoB)) fun sB =>
     (sB, B.sub vloJ (B.mul sB bp.vLoB)))

/-- Linear secant `(m, z)` through `(B_lo, vLoB)` and `(B_hi, vHiB)` matching `CoreRows.row_hc_*` & `Rows.row99..110`. -/
def secLinB (bp : BoxParams) (vLoB vHiB : B) : B × B :=
  bsel (qEq bp.bLo bp.bHi)
    (⟨B.cO, 0, band vLoB.ok vHiB.ok⟩, vLoB)
    (B.withStrict (B.div (B.sub vHiB vLoB) (B.sub bp.bHiB bp.bLoB)) fun mB =>
     (mB, B.sub vLoB (B.mul mB bp.bLoB)))

/-- `cap3 = √(3 V_hi³)`. -/
def cap3B (bp : BoxParams) : B :=
  B.sqrtNonneg (B.mul B.three (B.powNat bp.vHiB 3))

/-- `d2cap = V_hi * min(1, √(3 B_hi))`. -/
def d2capB (bp : BoxParams) : B :=
  B.mul bp.vHiB (B.min B.one (B.sqrtNonneg (B.mul B.three bp.bHiB)))

/-- `d4cap = V_hi² * min(3, √(105 B_hi))`. -/
def d4capB (bp : BoxParams) : B :=
  B.mul (B.sq bp.vHiB) (B.min B.three (B.sqrtNonneg (B.mul (B.ofInt 105) bp.bHiB)))

/-- `cap5 = √(45 V_hi⁵)`. -/
def cap5B (bp : BoxParams) : B :=
  B.sqrtNonneg (B.mul (B.ofInt 45) (B.powNat bp.vHiB 5))

/-- `err3 = √(6 * max(0, 1 - B_lo - V_lo) * V_hi³)`. -/
def err3B (bp : BoxParams) : B :=
  let et := B.max B.zero (B.sub (B.sub B.one bp.bLoB) bp.vLoB)
  B.sqrtNonneg (B.mul (B.mul B.six et) (B.powNat bp.vHiB 3))

/-- Regression error `e_a = 20 B_hi² cap3 + dv (10 cap3 + (15/2) V_hi²)`. -/
def eaB (bp : BoxParams) : B :=
  B.withStrict (cap3B bp) fun c3 =>
  B.withStrict (B.scalePow2 (B.sub bp.vHiB bp.vLoB) (-1)) fun dv =>
  B.add (B.mul (B.mul (B.ofInt 20) (B.sq bp.bHiB)) c3)
        (B.mul dv (B.add (B.mul (B.ofInt 10) c3) (B.mul (B.ofRat 15 2) (B.sq bp.vHiB))))

/-- Regression error `e_b = 8 B_hi² d2cap + 6 dv d2cap`. -/
def ebB (bp : BoxParams) : B :=
  B.withStrict (d2capB bp) fun d2 =>
  B.withStrict (B.scalePow2 (B.sub bp.vHiB bp.vLoB) (-1)) fun dv =>
  B.mul (B.add (B.mul B.eight (B.sq bp.bHiB)) (B.mul B.six dv)) d2

/-- Regression error `e_β = 3 db V_hi²`. -/
def ebetaB (bp : BoxParams) : B :=
  let db := B.scalePow2 (B.sub bp.bHiB bp.bLoB) (-1)
  B.mul (B.mul B.three db) (B.sq bp.vHiB)

/-- Forward HC exponent `k / (1 + (k - 1) r₀²)`. -/
def hcExpB (bp : BoxParams) (k : Nat) : B :=
  B.div (B.ofInt (Int.ofNat k))
        (B.add B.one (B.mul (B.ofInt (Int.ofNat (Nat.sub k 1))) (B.sq bp.r0B)))

/-- Borell `√·`-RHC exponent `1 / (2 - r₀²)`. -/
def rhcExpB (bp : BoxParams) : B :=
  B.inv (B.sub B.two (B.sq bp.r0B))

/-- Expand `(1 + s b)^m` into `[(0, l, C(m,l) * s^l)]` (for `s ∈ {-1, +1}`). -/
def binomOnePlusB (m : Nat) (negSign : Bool) : List (Nat × Nat × B) :=
  let rec go (l : Nat) : List (Nat × Nat × B) :=
    let cNat := chooseNat m l
    let cInt : Int := bsel (band negSign (Nat.beq (Nat.mod l 2) 1))
                           (Int.neg (Int.ofNat cNat)) (Int.ofNat cNat)
    let term := (0, l, B.ofInt cInt)
    match l with
    | 0 => [term]
    | l' + 1 => term :: go l'
  go m

/-- Expand `2^{-k} ∑_{0 ≤ 2j ≤ k} C(k, 2j) a^{2j} (1 ± b)^{k - 2j}` for `(u₁^k+u₂^k)/2` (`negB = true`)
and `(v₁^k+v₂^k)/2` (`negB = false`). -/
def hcUVPolyF (k : Nat) (negB : Bool) : List (Nat × Nat × B) :=
  let den := Nat.pow 2 k
  let rec goJ (j : Nat) : List (Nat × Nat × B) :=
    let twoJ := Nat.mul 2 j
    let rem := Nat.sub k twoJ
    let cJ := chooseNat k twoJ
    let rec goL (l : Nat) : List (Nat × Nat × B) :=
      let cNat := Nat.mul cJ (chooseNat rem l)
      let cInt : Int := bsel (band negB (Nat.beq (Nat.mod l 2) 1))
                             (Int.neg (Int.ofNat cNat)) (Int.ofNat cNat)
      let term := (twoJ, l, B.ofRat cInt den)
      match l with
      | 0 => [term]
      | l' + 1 => term :: goL l'
    let cur := goL rem
    match j with
    | 0 => cur
    | j' + 1 => List.append cur (goJ j')
  goJ (Nat.div k 2)

/-- Expand `(f₁^k + (1 - f₁)^k + f₂^k + (1 - f₂)^k) / 4` where `f₁ = (1 + a + r₀ b)/2`,
`f₂ = (1 + a - r₀ b)/2`:
`2^{-k} ∑_{m=0}^{⌊k/2⌋} ∑_{l=0}^m C(k, 2m) C(2m, 2l) r₀^{2l} a^{2m - 2l} b^{2l}`. -/
def hcFPolyF (k : Nat) (r0B : B) : List (Nat × Nat × B) :=
  let den := Nat.pow 2 k
  let r02 := B.sq r0B
  let rec goM (m : Nat) : List (Nat × Nat × B) :=
    let twoM := Nat.mul 2 m
    let cM := chooseNat k twoM
    let rec goL (l : Nat) : List (Nat × Nat × B) :=
      let twoL := Nat.mul 2 l
      let cNat := Nat.mul cM (chooseNat twoM twoL)
      let coeff := B.mul (B.ofRat (Int.ofNat cNat) den) (B.powNat r02 l)
      let term := (Nat.sub twoM twoL, twoL, coeff)
      match l with
      | 0 => [term]
      | l' + 1 => term :: goL l'
    let cur := goL m
    match m with
    | 0 => cur
    | m' + 1 => List.append cur (goM m')
  goM (Nat.div k 2)

/-! ## 5. Equality (`h₀..h₄`) and Row (`0..114`) Polynomial & RHS Evaluators -/

/-- Separable polynomial of equality `h_j` (`j ∈ 0..4`) anchored at `r = bp.r0`. -/
def evalEqPoly (bp : BoxParams) (j : Nat) (st : SrcState) : SepRowPoly :=
  let c := st.cB
  let d := st.dB
  let r0 := bp.r0B
  match j with
  | 0 => ⟨[], [], [], [B.one], B.zero, B.zero, B.zero, B.zero⟩
  | 1 => ⟨[(0, 1, B.one)], [], [], [B.neg d], B.zero, B.zero, B.zero, B.zero⟩
  | 2 => ⟨[], [], [], [B.zero, c, B.negOne], B.zero, B.zero, B.zero, B.zero⟩
  | 3 => ⟨[], [B.zero, B.one], [], [B.zero, B.zero, B.neg r0], B.zero, B.zero, B.zero, B.zero⟩
  | 4 =>
    let r02 := B.sq r0
    let r03 := B.mul r02 r0
    let inv3 := B.ofRat 1 3
    ⟨[], [B.zero, B.zero, B.zero, inv3], [],
     [B.zero, B.zero, B.zero, B.mul (B.neg (B.mul r03 c)) inv3,
      B.mul (B.neg (B.mul r0 (B.sub B.one r02))) inv3],
     B.zero, B.zero, B.zero, B.zero⟩
  | _ => SepRowPoly.invalid

/-- RHS of equality `h_j` (`1` for `j = 0`, `0` for `j = 1..4`, invalid otherwise). -/
def evalEqRhs : Nat → B
  | 0 => B.one
  | 1 | 2 | 3 | 4 => B.zero
  | _ => ⟨0, 0, false⟩

/-- Helper: McCormick `(B0, V0, σ)` for Rows `7..10`. -/
def mcCormickSpec (bp : BoxParams) (idx : Nat) : B × B × B :=
  match idx with
  | 7  => (bp.bLoB, bp.vLoB, B.one)
  | 8  => (bp.bHiB, bp.vHiB, B.one)
  | 9  => (bp.bLoB, bp.vHiB, B.negOne)
  | _  => (bp.bHiB, bp.vLoB, B.negOne)

/-- Helper: `(z, B0, V0)` for coupled `(d, Y²)` Rows `26..33`. -/
def coupledDY2Spec (bp : BoxParams) (idx : Nat) : B × B × B :=
  match idx with
  | 26 => (B.half,   bp.bLoB, bp.vLoB)
  | 27 => (B.half,   bp.bHiB, bp.vHiB)
  | 28 => (B.one,    bp.bLoB, bp.vLoB)
  | 29 => (B.one,    bp.bHiB, bp.vHiB)
  | 30 => (B.two,    bp.bLoB, bp.vLoB)
  | 31 => (B.two,    bp.bHiB, bp.vHiB)
  | 32 => (B.negOne, bp.bLoB, bp.vHiB)
  | _  => (B.negOne, bp.bHiB, bp.vLoB)

/-- Helper: `z` for coupled `(c, Y³)` Rows `34..37`. -/
def coupledCY3Z : Nat → B
  | 34 => B.ofRat 1 8
  | 35 => B.ofRat 1 4
  | 36 => B.half
  | _  => B.one

/-- Helper: `k` for forward HC Rows `40..49` (`k ∈ {2,3,4,6,8}`). -/
def hc40K : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | _ => 8

/-- Helper: `(z3, z5)` for chaos Rows `58..66`. -/
def chaosZ3Z5 (idx : Nat) : B × B :=
  let off := Nat.sub idx 58
  let z3 := match Nat.div off 3 with
    | 0 => B.ofRat 1 8
    | 1 => B.ofRat 1 4
    | _ => B.half
  let z5 := match Nat.mod off 3 with
    | 0 => B.ofRat (-1) 32
    | 1 => B.ofRat (-1) 16
    | _ => B.ofRat (-1) 8
  (z3, z5)

/-- Helper: `k` for complement HC Rows `103..106` & `107..110` (`k ∈ {2,3,4,6}`). -/
def hcCompK : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | _ => 6

/-- Helper: `k` for full-cube HC Rows `111..114` (`k ∈ {3,4,6,8}`). -/
def hcFullK : Nat → Nat
  | 0 => 3
  | 1 => 4
  | 2 => 6
  | _ => 8

/-- Separable polynomial of active Base97 / HC / RHC row `idx ∈ [0..114]` anchored at `r = bp.r0`
(returns `SepRowPoly.invalid` on banned/disallowed slots). -/
def evalRowPoly (bp : BoxParams) (idx : Nat) (st : SrcState) : SepRowPoly :=
  if bnot (isRowAllowed bp idx) then SepRowPoly.invalid
  else
  let c := st.cB
  let d := st.dB
  let r0 := bp.r0B
  let bSum := B.add bp.bLoB bp.bHiB
  let bm := B.scalePow2 bSum (-1)
  let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
  let cb := B.sub (B.mul bSum d) (B.mul bp.bLoB bp.bHiB)
  if Nat.beq idx 0 then ⟨[], [], [], [d], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 1 then ⟨[], [], [], [B.neg d], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 2 then ⟨[], [], [], [B.zero, B.zero, B.one], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 3 then ⟨[], [], [], [B.zero, B.zero, B.negOne], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 4 then ⟨[], [], [], [d, B.zero, B.one], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 5 then ⟨[], [], [], [B.mul (B.scalePow2 bm 1) d, B.zero, B.one], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 6 then ⟨[], [], [], [B.neg (B.mul bSum d), B.zero, B.negOne], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 10 then
    let (b0, v0, sig) := mcCormickSpec bp idx
    let r02 := B.sq r0
    let om := B.sub B.one r02
    ⟨[], [], [B.zero, B.zero, B.neg sig],
     [B.mul sig (B.mul om (B.mul v0 d)), B.zero, B.mul sig (B.add (B.mul r02 d) (B.mul om b0))],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 11 then
    let r02 := B.sq r0
    let r04 := B.sq r02
    ⟨[(2, 0, B.one)], [], [], [B.mul r04 d, B.zero, B.neg (B.mul r02 (B.sub B.one r02))],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 12 then
    let r02 := B.sq r0
    ⟨[(2, 0, B.one), (1, 0, B.neg (B.mul r02 c))], [], [],
     [B.zero, B.zero, B.neg (B.mul r02 (B.sub B.one r0))],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 13 then
    ⟨[(0, 2, B.one), (0, 1, B.neg (B.mul r0 d))], [], [],
     [B.neg (B.mul (B.sub B.one r0) cb)],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 14 then
    let om := B.sub B.one r0
    let od := B.sub B.one d
    let qtr := B.ofRat 1 4
    let c0 := B.scalePow2 (B.sub (B.sub B.one (B.mul r0 od))
                                 (B.mul om (B.add (B.sub B.one (B.scalePow2 d 1)) cb))) (-2)
    ⟨[(2, 0, qtr), (1, 0, B.scalePow2 (B.neg (B.mul r0 c)) (-2)),
      (0, 2, qtr), (0, 1, B.scalePow2 (B.add B.negTwo (B.mul r0 od)) (-2))],
     [], [], [c0], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 15 then
    let r02 := B.sq r0
    let r03 := B.mul r02 r0
    let k := B.mul r02 (B.sub B.one r0)
    ⟨[(2, 0, B.one), (0, 2, r02), (1, 0, B.neg (B.mul r02 c)), (0, 1, B.neg (B.mul r03 d))],
     [], [], [B.neg (B.mul k cb), B.zero, B.neg k], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 16 then
    let r02 := B.sq r0
    let k := B.mul r02 (B.sub B.one r02)
    ⟨[(2, 0, B.one), (0, 2, r02)], [], [], [B.neg (B.mul k cb), B.zero, B.neg k],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 21 then
    let j := Nat.sub idx 15
    let (s, _) := secPowB bp j
    let invDf := B.ofRat 1 (dfactOddNat j)
    let cList := match j with
      | 2 => [B.zero, B.zero, B.neg s, B.zero, invDf]
      | 3 => [B.zero, B.zero, B.neg s, B.zero, B.zero, B.zero, invDf]
      | 4 => [B.zero, B.zero, B.neg s, B.zero, B.zero, B.zero, B.zero, B.zero, invDf]
      | 5 => [B.zero, B.zero, B.neg s, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, invDf]
      | _ => [B.zero, B.zero, B.neg s, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, invDf]
    ⟨[], [], [], cList, B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 22 then
    ⟨[], [], [], [B.zero, B.zero, B.sub (B.mul B.six vm) (B.scalePow2 (B.sq bp.bHiB) 1), B.zero, B.negOne],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 23 then
    ⟨[], [], [], [B.zero, B.zero, B.scalePow2 vm 1, B.zero, B.negOne],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 24 then
    let (s3, _) := secPowB bp 3
    ⟨[], [], [], [B.zero, B.zero, B.neg (B.scalePow2 s3 1), B.zero, bp.vLoB, B.zero, B.ofRat (-1) 15],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 25 then
    let (s2, _) := secPowB bp 2
    let c2 := B.sub (B.mul B.six (B.sq vm)) (B.mul (B.mul (B.ofRat 8 5) (B.sq bp.bHiB)) s2)
    let c4 := B.div (B.sub (B.mul B.eight (B.sq bp.bLoB)) (B.mul (B.ofInt 15) bp.vHiB)) (B.ofInt 15)
    ⟨[], [], [], [B.zero, B.zero, c2, B.zero, c4, B.zero, B.ofRat 1 15],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 33 then
    let (z, b0, v0) := coupledDY2Spec bp idx
    let k := B.mul (B.powNat r0 3) (B.sub B.one r0)
    let z2 := B.sq z
    let c0 := B.sub (B.neg (B.mul (B.sub B.one r0) cb))
                    (B.mul k (B.add (B.mul (B.scalePow2 z 1) (B.sub (B.mul b0 v0) (B.mul v0 d)))
                                    (B.mul z2 (B.sq vm))))
    let c2 := B.neg (B.mul k (B.sub (B.mul (B.scalePow2 z 1) (B.sub d b0))
                                    (B.mul (B.scalePow2 z2 1) vm)))
    let c4 := B.neg (B.mul k z2)
    ⟨[(0, 2, B.one), (0, 1, B.neg (B.mul r0 d))], [], [],
     [c0, B.zero, c2, B.zero, c4], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 37 then
    let z := coupledCY3Z idx
    let r02 := B.sq r0
    let k := B.mul (B.powNat r0 5) (B.sub B.one r0)
    let z2 := B.sq z
    let (s3, i3) := secPowB bp 3
    let c0 := B.neg (B.mul (B.mul k z2) (B.mul (B.ofRat 3 2) i3))
    let c2 := B.sub (B.neg (B.mul r02 (B.sub B.one r0)))
                    (B.mul (B.mul k z2) (B.mul (B.ofRat 3 2) s3))
    let c3 := B.neg (B.mul (B.mul k (B.scalePow2 z 1)) c)
    let c4 := B.mul k (B.add (B.scalePow2 z 1) (B.mul (B.mul (B.ofRat 9 4) z2) bp.vLoB))
    let c6 := B.neg (B.mul (B.mul k (B.ofRat 3 4)) z2)
    ⟨[(2, 0, B.one), (1, 0, B.neg (B.mul r02 c))], [], [],
     [c0, B.zero, c2, c3, c4, B.zero, c6], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 49 then
    let off := Nat.sub idx 40
    let k := hc40K (Nat.div off 2)
    let e := hcExpB bp k
    if Nat.beq (Nat.mod off 2) 0 then
      let uLo := rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) e
      let uHi := rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) e
      let (m, _) := secLinB bp uLo uHi
      ⟨hcUVPolyF k true, [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.zero, B.zero⟩
    else
      let uLo := rpow01Ball bp.bLoB e
      let uHi := rpow01Ball bp.bHiB e
      let (m, _) := secLinB bp uLo uHi
      ⟨[(0, k, B.one)], [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 50 then
    let r02 := B.sq r0
    let r05 := B.powNat r0 5
    let k := B.mul (B.powNat r0 3) (B.sub B.one r02)
    let q6 := B.mul (B.mul r0 (B.sub B.one r02)) (B.sub B.two (B.mul B.three r02))
    let (s3, _) := secPowB bp 3
    ⟨[], [B.zero, B.zero, B.zero, B.zero, B.zero, B.ofRat 1 15], [],
     [B.zero, B.zero, B.neg (B.mul k s3),
      B.neg (B.mul (B.mul (B.ofRat 2 3) (B.mul k vm)) c),
      B.mul (B.ofRat 1 6) (B.mul k vm),
      B.neg (B.div (B.mul r05 c) (B.ofInt 15)),
      B.neg (B.div q6 (B.ofInt 30))],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 51 then
    let r02 := B.sq r0
    let r05 := B.powNat r0 5
    let k := B.mul (B.powNat r0 3) (B.sub B.one r02)
    let q6 := B.mul (B.mul r0 (B.sub B.one r02)) (B.sub B.two (B.mul B.three r02))
    ⟨[], [B.zero, B.zero, B.zero, B.zero, B.zero, B.ofRat (-1) 15], [],
     [B.zero, B.zero, B.mul (B.mul B.three k) (B.sq vm),
      B.mul (B.mul (B.ofRat 2 3) (B.mul k vm)) c,
      B.neg (B.mul (B.ofRat 1 6) (B.mul k vm)),
      B.div (B.mul r05 c) (B.ofInt 15),
      B.div q6 (B.ofInt 30)],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 52 then
    let r02 := B.sq r0
    let r04 := B.sq r02
    let k2 := B.mul r02 (B.sub B.one r02)
    let hs := B.mul (B.sub B.one r02) (B.sub B.one (B.mul B.three r02))
    let (s2, _) := secPowB bp 2
    ⟨[], [], [B.zero, B.zero, B.zero, B.zero, B.ofRat 1 3],
     [B.zero, B.zero, B.neg (B.mul (B.scalePow2 k2 1) (B.add (B.mul vm d) (B.mul bp.bHiB s2))),
      B.zero, B.neg (B.div (B.add (B.mul r04 d) (B.mul bm hs)) B.three)],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 53 then
    let r02 := B.sq r0
    let r04 := B.sq r02
    let k2 := B.mul r02 (B.sub B.one r02)
    let hs := B.mul (B.sub B.one r02) (B.sub B.one (B.mul B.three r02))
    ⟨[], [], [B.zero, B.zero, B.zero, B.zero, B.ofRat (-1) 3],
     [B.zero, B.zero, B.mul (B.scalePow2 k2 1) (B.add (B.mul vm d) (B.scalePow2 (B.mul bp.bLoB vm) 1)),
      B.zero, B.div (B.add (B.mul r04 d) (B.mul bm hs)) B.three],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.beq idx 54 then
    let (s2, _) := secPowB bp 2
    let c2 := B.sub (B.mul B.three (B.sq vm)) (B.scalePow2 (B.mul (B.sq bp.bHiB) s2) 1)
    ⟨[], [], [], [B.zero, B.zero, c2, B.zero, B.zero, B.zero, B.ofRat (-1) 15],
     B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 57 then
    let j := Nat.sub idx 51
    let cj := B.ofInt (Int.ofNat (chooseNat j 2))
    let (s, _) := secPowB bp (Nat.sub j 1)
    let c2 := B.sub (B.mul (B.ofInt (Int.ofNat j)) (B.powNat vm (Nat.sub j 1)))
                    (B.mul (B.mul cj (B.sq bp.bHiB)) s)
    let negInvDf := B.ofRat (-1) (dfactOddNat j)
    let cList := match j with
      | 4 => [B.zero, B.zero, c2, B.zero, B.zero, B.zero, B.zero, B.zero, negInvDf]
      | 5 => [B.zero, B.zero, c2, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, negInvDf]
      | _ => [B.zero, B.zero, c2, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, negInvDf]
    ⟨[], [], [], cList, B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 66 then
    let (z3, z5) := chaosZ3Z5 idx
    let r02 := B.sq r0
    let r03 := B.mul r02 r0
    let k3 := B.mul (B.powNat r0 5) (B.sub B.one r0)
    let k5 := B.mul (B.powNat r0 7) (B.sub B.one r03)
    let z32 := B.sq z3
    let z52 := B.sq z5
    let (s3, i3) := secPowB bp 3
    let (s5, i5) := secPowB bp 5
    let ea := eaB bp
    let c0 := B.sub (B.neg (B.mul (B.mul k3 z32) (B.mul (B.ofRat 3 2) i3)))
                    (B.mul k5 (B.add (B.mul (B.scalePow2 z5 1) (B.sub (B.neg (B.mul (B.ofInt 15) i3)) ea))
                                     (B.mul z52 (B.mul (B.ofInt 120) i5))))
    let c2 := B.sub (B.sub (B.neg (B.mul r02 (B.sub B.one r0)))
                           (B.mul (B.mul k3 z32) (B.mul (B.ofRat 3 2) s3)))
                    (B.mul k5 (B.add (B.mul (B.ofInt (-30)) (B.mul z5 s3))
                                     (B.mul (B.ofInt 120) (B.mul z52 s5))))
    let c3 := B.add (B.neg (B.mul (B.mul k3 (B.scalePow2 z3 1)) c))
                    (B.mul (B.mul k5 (B.mul (B.ofInt 20) (B.mul z5 vm))) c)
    let c4 := B.sub (B.mul k3 (B.add (B.scalePow2 z3 1) (B.mul (B.mul (B.ofRat 9 4) z32) bp.vLoB)))
                    (B.mul k5 (B.mul B.five (B.mul z5 vm)))
    let c5 := B.neg (B.mul (B.mul k5 (B.scalePow2 z5 1)) c)
    let c6 := B.sub (B.neg (B.mul (B.mul k3 (B.ofRat 3 4)) z32))
                    (B.mul k5 (B.mul B.three z5))
    ⟨[(2, 0, B.one), (1, 0, B.neg (B.mul r02 c))], [], [],
     [c0, B.zero, c2, c3, c4, c5, c6], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 96 then
    let wMin := rowWMinB bp
    let bHi2 := B.sq bp.bHiB
    let c0 := khintchineC0B bHi2 wMin
    let (s, cap) :=
      if Nat.ble idx 82 then (tsB (Nat.sub idx 76), c0)
      else if Nat.ble idx 89 then (tsB (Nat.sub idx 83), khintchineRefCapB c0)
      else (tsB (Nat.sub idx 90), khintchineSteinCapB bHi2 wMin c0)
    let aB := B.sub (B.mul (B.ofRat 3 2) s) kappaB
    let dB := B.sub aB cap
    ⟨[], [], [], [B.mul (B.mul dB bSum) d, B.zero, aB], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 102 then
    let e := rhcExpB bp
    if Nat.beq idx 99 then
      let lLo := rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) e
      let lHi := rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) e
      let (m, _) := secLinB bp (B.neg lLo) (B.neg lHi)
      ⟨[], [], [], [B.neg (B.mul m d)], B.one, B.zero, B.zero, B.zero⟩
    else if Nat.beq idx 100 then
      let lLo := rpow01Ball bp.bLoB e
      let lHi := rpow01Ball bp.bHiB e
      let (m, _) := secLinB bp (B.neg lLo) (B.neg lHi)
      ⟨[], [], [], [B.neg (B.mul m d)], B.zero, B.one, B.zero, B.zero⟩
    else if Nat.beq idx 101 then
      let lLo := rpow01Ball (B.sub B.one bp.bLoB) e
      let lHi := rpow01Ball (B.sub B.one bp.bHiB) e
      let (m, _) := secLinB bp (B.neg lLo) (B.neg lHi)
      ⟨[], [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.one, B.zero⟩
    else
      let lLo := rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) e
      let lHi := rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) e
      let (m, _) := secLinB bp (B.neg lLo) (B.neg lHi)
      ⟨[], [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.zero, B.one⟩
  else if Nat.ble idx 106 then
    let k := hcCompK (Nat.sub idx 103)
    let e := hcExpB bp k
    let uLo := rpow01Ball (B.sub B.one bp.bLoB) e
    let uHi := rpow01Ball (B.sub B.one bp.bHiB) e
    let (m, _) := secLinB bp uLo uHi
    ⟨binomOnePlusB k true, [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.zero, B.zero⟩
  else if Nat.ble idx 110 then
    let k := hcCompK (Nat.sub idx 107)
    let e := hcExpB bp k
    let uLo := rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) e
    let uHi := rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) e
    let (m, _) := secLinB bp uLo uHi
    ⟨hcUVPolyF k false, [], [], [B.neg (B.mul m d)], B.zero, B.zero, B.zero, B.zero⟩
  else
    let k := hcFullK (Nat.sub idx 111)
    ⟨hcFPolyF k r0, [], [], [], B.zero, B.zero, B.zero, B.zero⟩

/-- RHS upper enclosure of active Base97 / HC / RHC row `idx ∈ [0..114]` evaluated at correlation
ball `rB` (returns `ok = false` on banned/disallowed slots). -/
def evalRowRhsAt (bp : BoxParams) (idx : Nat) (rB : B) : B :=
  if bnot (isRowAllowed bp idx) then ⟨0, 0, false⟩
  else
  let bSum := B.add bp.bLoB bp.bHiB
  let bm := B.scalePow2 bSum (-1)
  let vm := B.scalePow2 (B.add bp.vLoB bp.vHiB) (-1)
  if Nat.beq idx 0 then bp.bHiB
  else if Nat.beq idx 1 then B.neg bp.bLoB
  else if Nat.beq idx 2 then bp.vHiB
  else if Nat.beq idx 3 then B.neg bp.vLoB
  else if Nat.beq idx 4 then B.one
  else if Nat.beq idx 5 then B.add (B.ofRat 29 32) (B.sq bm)
  else if Nat.beq idx 6 then B.sub (B.ofRat (-2) 5) (B.mul bp.bLoB bp.bHiB)
  else if Nat.ble idx 10 then
    let (b0, v0, sig) := mcCormickSpec bp idx
    B.mul sig (B.mul (B.sub B.one (B.sq rB)) (B.mul b0 v0))
  else if Nat.beq idx 11 then B.powNat rB 4
  else if Nat.ble idx 15 then B.zero
  else if Nat.beq idx 16 then B.powNat rB 4
  else if Nat.ble idx 21 then (secPowB bp (Nat.sub idx 15)).2
  else if Nat.beq idx 22 then B.mul B.three (B.sq vm)
  else if Nat.beq idx 23 then B.sq vm
  else if Nat.beq idx 24 then B.scalePow2 (secPowB bp 3).2 1
  else if Nat.beq idx 25 then
    B.add (B.mul B.four (B.powNat vm 3))
          (B.mul (B.mul (B.ofRat 8 5) (B.sq bp.bHiB)) (secPowB bp 2).2)
  else if Nat.ble idx 37 then B.zero
  else if Nat.ble idx 49 then
    let off := Nat.sub idx 40
    let k := hc40K (Nat.div off 2)
    let e := hcExpB bp k
    if Nat.beq (Nat.mod off 2) 0 then
      let uLo := rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) e
      let uHi := rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) e
      (secLinB bp uLo uHi).2
    else
      let uLo := rpow01Ball bp.bLoB e
      let uHi := rpow01Ball bp.bHiB e
      (secLinB bp uLo uHi).2
  else if Nat.beq idx 50 then
    let r2 := B.sq rB
    let k := B.mul (B.powNat rB 3) (B.sub B.one r2)
    B.mul k (B.add (secPowB bp 3).2 (B.div (eaB bp) (B.ofInt 15)))
  else if Nat.beq idx 51 then
    let r2 := B.sq rB
    let k := B.mul (B.powNat rB 3) (B.sub B.one r2)
    B.mul k (B.add (B.scalePow2 (B.powNat vm 3) 1) (B.div (eaB bp) (B.ofInt 15)))
  else if Nat.beq idx 52 then
    let r2 := B.sq rB
    let k2 := B.mul r2 (B.sub B.one r2)
    let ha := B.mul (B.sub B.one r2) (B.add B.one (B.mul B.three r2))
    let num := B.add (B.add (B.mul (B.mul B.six k2) (B.mul bp.bHiB (secPowB bp 2).2))
                            (B.mul k2 (ebB bp)))
                     (B.mul ha (ebetaB bp))
    B.div num B.three
  else if Nat.beq idx 53 then
    let r2 := B.sq rB
    let k2 := B.mul r2 (B.sub B.one r2)
    let ha := B.mul (B.sub B.one r2) (B.add B.one (B.mul B.three r2))
    let num := B.add (B.add (B.mul (B.mul B.six k2) (B.mul bp.bLoB (B.sq vm)))
                            (B.mul k2 (ebB bp)))
                     (B.mul ha (ebetaB bp))
    B.div num B.three
  else if Nat.beq idx 54 then
    B.add (B.scalePow2 (B.powNat vm 3) 1)
          (B.scalePow2 (B.mul (B.sq bp.bHiB) (secPowB bp 2).2) 1)
  else if Nat.ble idx 57 then
    let j := Nat.sub idx 51
    let cj := B.ofInt (Int.ofNat (chooseNat j 2))
    B.add (B.mul (B.ofInt (Int.ofNat (Nat.sub j 1))) (B.powNat vm j))
          (B.mul (B.mul cj (B.sq bp.bHiB)) (secPowB bp (Nat.sub j 1)).2)
  else if Nat.ble idx 66 then B.zero
  else if Nat.ble idx 96 then
    let wMin := rowWMinB bp
    let bHi2 := B.sq bp.bHiB
    let c0 := khintchineC0B bHi2 wMin
    let (s, cap) :=
      if Nat.ble idx 82 then (tsB (Nat.sub idx 76), c0)
      else if Nat.ble idx 89 then (tsB (Nat.sub idx 83), khintchineRefCapB c0)
      else (tsB (Nat.sub idx 90), khintchineSteinCapB bHi2 wMin c0)
    let aB := B.sub (B.mul (B.ofRat 3 2) s) kappaB
    let dB := B.sub aB cap
    let bProd := B.mul bp.bLoB bp.bHiB
    let bm2 := B.sq bm
    B.add (B.scalePow2 (B.powNat s 3) (-1)) (B.max (B.mul dB bProd) (B.mul dB bm2))
  else if Nat.ble idx 102 then
    let e := rhcExpB bp
    if Nat.beq idx 99 then
      let lLo := rpow01Ball (B.scalePow2 (B.sub B.one bp.bLoB) (-1)) e
      let lHi := rpow01Ball (B.scalePow2 (B.sub B.one bp.bHiB) (-1)) e
      (secLinB bp (B.neg lLo) (B.neg lHi)).2
    else if Nat.beq idx 100 then
      let lLo := rpow01Ball bp.bLoB e
      let lHi := rpow01Ball bp.bHiB e
      (secLinB bp (B.neg lLo) (B.neg lHi)).2
    else if Nat.beq idx 101 then
      let lLo := rpow01Ball (B.sub B.one bp.bLoB) e
      let lHi := rpow01Ball (B.sub B.one bp.bHiB) e
      (secLinB bp (B.neg lLo) (B.neg lHi)).2
    else
      let lLo := rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) e
      let lHi := rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) e
      (secLinB bp (B.neg lLo) (B.neg lHi)).2
  else if Nat.ble idx 106 then
    let k := hcCompK (Nat.sub idx 103)
    let e := hcExpB bp k
    let uLo := rpow01Ball (B.sub B.one bp.bLoB) e
    let uHi := rpow01Ball (B.sub B.one bp.bHiB) e
    (secLinB bp uLo uHi).2
  else if Nat.ble idx 110 then
    let k := hcCompK (Nat.sub idx 107)
    let e := hcExpB bp k
    let uLo := rpow01Ball (B.scalePow2 (B.add B.one bp.bLoB) (-1)) e
    let uHi := rpow01Ball (B.scalePow2 (B.add B.one bp.bHiB) (-1)) e
    (secLinB bp uLo uHi).2
  else
    let k := hcFullK (Nat.sub idx 111)
    rpow01Ball B.half (hcExpB bp k)

/-- Box-uniform RHS enclosure of row `idx` across `r ∈ [rLo, rHi]` (using `bp.rIvB`). -/
def evalRowRhs (bp : BoxParams) (idx : Nat) : B :=
  evalRowRhsAt bp idx bp.rIvB

/-- RHS enclosure of row `idx` evaluated at the upper anchor `bp.r0B`. -/
def evalRowRhsAnchor (bp : BoxParams) (idx : Nat) : B :=
  evalRowRhsAt bp idx bp.r0B


end YuQ9.Cert.Base97Eval


