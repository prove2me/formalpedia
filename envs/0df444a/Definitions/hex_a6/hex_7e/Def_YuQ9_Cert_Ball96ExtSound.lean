-- Prove2me | Definitions.hex_a6.hex_7e.Def_YuQ9_Cert_Ball96ExtSound
-- name    : YuQ9_Cert_Ball96ExtSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:29:19.908818+00:00
-- url     : https://prove2.me/theorems/a67ee2fd-bc0c-5fe9-9502-be4c2dbc4148
-- title:
--   YuQ9.Cert.Ball96ExtSound: verbatim lift of upstream YuQ9/Cert/Ball96ExtSound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Ball96ExtSound.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 38 public constants, 20 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 563-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_44.hex_8a.Def_YuQ9_Cert_Ball96ExtCoreSound
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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


