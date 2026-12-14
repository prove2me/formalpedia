-- Prove2me | Definitions.hex_2d.hex_8f.Def_RNotes_P2M_PartI_theorem_13_8_1_aux
-- name    : RNotes_P2M_PartI_theorem_13_8_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:05:05.032212+00:00
-- url     : https://prove2.me/theorems/2d8fa049-a1f9-5096-a3b7-5bf67cbe8975
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_8_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_8_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_8_1_aux of the rnote repository at d8d674d3.

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Auxiliary lemmas for `theorem_13_8_1`: the bridge between `ch13Gaussian` and the
upstream Gaussian binomial coefficients, the uniform bound, and the pointwise limit.
-/

namespace RamanujanLostNotebook.PartI

noncomputable section

open Filter
open scoped Topology

/-- `ch13Gaussian` vanishes above the diagonal. -/
private theorem t1381_above (q : ℂ) (n j : ℕ) (h : n < j) :
    ch13Gaussian q n j = 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [ch13Gaussian]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [ch13Gaussian, ih j (by omega), ih (j+1) (by omega), mul_zero, add_zero]

/-- `ch13Gaussian` agrees with the upstream Gaussian binomial coefficient. -/
theorem t1381_gauss_eq (q : ℂ) (n j : ℕ) :
    ch13Gaussian q n j = RNotes.Upstream.gaussianBinomial q n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [ch13Gaussian]
    | succ j => simp [ch13Gaussian]
  | succ n ih =>
    cases j with
    | zero => simp [ch13Gaussian]
    | succ j =>
      by_cases hj : j ≤ n
      · rw [show ch13Gaussian q (n + 1) (j + 1) =
            ch13Gaussian q n j + q ^ (j + 1) * ch13Gaussian q n (j + 1) from rfl]
        rw [ih j, ih (j + 1),
          RNotes.Upstream.gaussianBinomial_pascal q n j hj]
        ring
      · have hnj : n < j := Nat.lt_of_not_ge hj
        rw [t1381_above q (n + 1) (j + 1) (by omega),
          RNotes.Upstream.gaussianBinomial_eq_zero_of_lt q (by omega)]

/-- The Euler q-Pochhammer symbol agrees with the finite q-Pochhammer at `x`. -/
private theorem t1381_euler_eq (x : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPochhammer x n = RNotes.Upstream.finiteQPoch x x n := by
  change RNotesQseries.qPochhammer x n = RNotesQseries.qPoch x x n
  rw [← RNotesQseries.qPoch_q_eq_qPochhammer]

/-- Product formula for the Gaussian binomial coefficient. -/
private theorem t1381_prod_formula (x : ℂ) (n j : ℕ) (hj : j ≤ n) :
    RNotes.Upstream.gaussianBinomial x n j * RNotes.Upstream.finiteQPoch x x j *
      RNotes.Upstream.finiteQPoch x x (n - j) = RNotes.Upstream.finiteQPoch x x n := by
  rw [← t1381_euler_eq x j, ← t1381_euler_eq x (n - j), ← t1381_euler_eq x n]
  exact RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer x n j hj

/-- The Gaussian binomial coefficients are uniformly bounded. -/
theorem t1381_uniform_bound (x : ℂ) (hx : ‖x‖ < 1) :
    ∃ B : ℝ, ∀ n j : ℕ, ‖RNotes.Upstream.gaussianBinomial x n j‖ ≤ B := by
  have hs : Tendsto (fun m : ℕ => RNotes.Upstream.finiteQPoch x x m) atTop
      (𝓝 (RNotes.qPochhammerInfinity x x)) := RNotes.tendsto_finiteQPoch_atTop x x hx
  have hL : RNotes.qPochhammerInfinity x x ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero x hx
  obtain ⟨C1, hC1⟩ :=
    (Metric.isBounded_range_of_tendsto (fun m : ℕ => RNotes.Upstream.finiteQPoch x x m) hs).exists_norm_le
  have hsinv : Tendsto (fun m : ℕ => (RNotes.Upstream.finiteQPoch x x m)⁻¹) atTop
      (𝓝 ((RNotes.qPochhammerInfinity x x)⁻¹)) := hs.inv₀ hL
  obtain ⟨C2, hC2⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun m : ℕ => (RNotes.Upstream.finiteQPoch x x m)⁻¹) hsinv).exists_norm_le
  refine ⟨C1 * C2 ^ 2, ?_⟩
  intro n j
  by_cases hj : j ≤ n
  · have hsj : RNotes.Upstream.finiteQPoch x x j ≠ 0 :=
      RNotes.finiteEulerPochhammer_ne_zero x hx j
    have hsjn : RNotes.Upstream.finiteQPoch x x (n - j) ≠ 0 :=
      RNotes.finiteEulerPochhammer_ne_zero x hx (n - j)
    have hG : RNotes.Upstream.gaussianBinomial x n j =
        RNotes.Upstream.finiteQPoch x x n * (RNotes.Upstream.finiteQPoch x x j)⁻¹ *
          (RNotes.Upstream.finiteQPoch x x (n - j))⁻¹ := by
      rw [← t1381_prod_formula x n j hj]
      field_simp [hsj, hsjn]
    rw [hG, norm_mul, norm_mul]
    have h1 : ‖RNotes.Upstream.finiteQPoch x x n‖ ≤ C1 := hC1 _ ⟨n, rfl⟩
    have h2 : ‖(RNotes.Upstream.finiteQPoch x x j)⁻¹‖ ≤ C2 := hC2 _ ⟨j, rfl⟩
    have h3 : ‖(RNotes.Upstream.finiteQPoch x x (n - j))⁻¹‖ ≤ C2 := hC2 _ ⟨n - j, rfl⟩
    have hC1nn : 0 ≤ C1 := le_trans (norm_nonneg _) h1
    have hC2nn : 0 ≤ C2 := le_trans (norm_nonneg _) h2
    calc ‖RNotes.Upstream.finiteQPoch x x n‖ * ‖(RNotes.Upstream.finiteQPoch x x j)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch x x (n - j))⁻¹‖
        ≤ (C1 * C2) * C2 := by
          exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hC1nn) h3
            (norm_nonneg _) (mul_nonneg hC1nn hC2nn)
      _ = C1 * C2 ^ 2 := by ring
  · have hzero : RNotes.Upstream.gaussianBinomial x n j = 0 :=
      RNotes.Upstream.gaussianBinomial_eq_zero_of_lt x (Nat.lt_of_not_ge hj)
    rw [hzero, norm_zero]
    have hC2nn : 0 ≤ C2 := le_trans (norm_nonneg _) (hC2 _ ⟨0, rfl⟩)
    have hC1nn : 0 ≤ C1 := le_trans (norm_nonneg _) (hC1 _ ⟨0, rfl⟩)
    nlinarith [sq_nonneg C2]

/-- The norm series `∑ ‖q‖^(k²) ‖a‖^k` is summable. -/
theorem t1381_summable_norm (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => ‖q‖ ^ (k * k) * ‖a‖ ^ k) := by
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖a‖ + 1) by positivity) hq
  have hJ' : ‖a‖ * ‖q‖ ^ J < 1 := by
    rcases eq_or_ne a 0 with ha | ha
    · simp [ha]
    · have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have h1 : ‖a‖ * ‖q‖ ^ J < ‖a‖ * (1 / (‖a‖ + 1)) :=
        mul_lt_mul_of_pos_left hJ hapos
      have h2 : ‖a‖ * (1 / (‖a‖ + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith [norm_nonneg a]
      linarith
  have hgeom : Summable (fun j : ℕ => (‖a‖ * ‖q‖ ^ J) ^ j) :=
    summable_geometric_of_lt_one (mul_nonneg (norm_nonneg a) (pow_nonneg (norm_nonneg q) J)) hJ'
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [eventually_ge_atTop J] with j hj
  have hjj : J * j ≤ j * j := Nat.mul_le_mul_right j hj
  have hqpow : ‖q‖ ^ (j * j) ≤ ‖q‖ ^ (J * j) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hjj
  have hpow : ‖q‖ ^ (J * j) = (‖q‖ ^ J) ^ j := by rw [pow_mul]
  calc ‖‖q‖ ^ (j * j) * ‖a‖ ^ j‖ = ‖q‖ ^ (j * j) * ‖a‖ ^ j := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg q) _)
          (pow_nonneg (norm_nonneg a) _))]
    _ ≤ (‖q‖ ^ J) ^ j * ‖a‖ ^ j :=
        mul_le_mul_of_nonneg_right (hqpow.trans_eq hpow) (pow_nonneg (norm_nonneg a) j)
    _ = (‖a‖ * ‖q‖ ^ J) ^ j := by rw [mul_pow]; ring

/-- The inverses of the finite Euler q-Pochhammer symbols are uniformly bounded. -/
theorem t1381_inv_bound (x : ℂ) (hx : ‖x‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(RNotes.Upstream.finiteQPoch x x n)⁻¹‖ ≤ C := by
  have hs : Tendsto (fun m : ℕ => RNotes.Upstream.finiteQPoch x x m) atTop
      (𝓝 (RNotes.qPochhammerInfinity x x)) := RNotes.tendsto_finiteQPoch_atTop x x hx
  have hL : RNotes.qPochhammerInfinity x x ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero x hx
  have hsinv : Tendsto (fun m : ℕ => (RNotes.Upstream.finiteQPoch x x m)⁻¹) atTop
      (𝓝 ((RNotes.qPochhammerInfinity x x)⁻¹)) := hs.inv₀ hL
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun m : ℕ => (RNotes.Upstream.finiteQPoch x x m)⁻¹) hsinv).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/-- Pointwise limit of the Gaussian binomial coefficients. -/
theorem t1381_pointwise (x : ℂ) (hx : ‖x‖ < 1) (j : ℕ) :
    Tendsto (fun n : ℕ => RNotes.Upstream.gaussianBinomial x n j) atTop
      (𝓝 ((RNotes.Upstream.finiteQPoch x x j)⁻¹)) := by
  have hs : Tendsto (fun m : ℕ => RNotes.Upstream.finiteQPoch x x m) atTop
      (𝓝 (RNotes.qPochhammerInfinity x x)) := RNotes.tendsto_finiteQPoch_atTop x x hx
  have hL : RNotes.qPochhammerInfinity x x ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero x hx
  have hsj : RNotes.Upstream.finiteQPoch x x j ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero x hx j
  have hsub : Tendsto (fun n : ℕ => RNotes.Upstream.finiteQPoch x x (n - j)) atTop
      (𝓝 (RNotes.qPochhammerInfinity x x)) :=
    hs.comp (tendsto_sub_atTop_nat j)
  have hlim : Tendsto (fun n : ℕ =>
      RNotes.Upstream.finiteQPoch x x n /
        (RNotes.Upstream.finiteQPoch x x j * RNotes.Upstream.finiteQPoch x x (n - j)))
      atTop (𝓝 ((RNotes.qPochhammerInfinity x x) /
        (RNotes.Upstream.finiteQPoch x x j * RNotes.qPochhammerInfinity x x))) :=
    hs.div (tendsto_const_nhds.mul hsub) (mul_ne_zero hsj hL)
  have hval : (RNotes.qPochhammerInfinity x x) /
      (RNotes.Upstream.finiteQPoch x x j * RNotes.qPochhammerInfinity x x) =
      (RNotes.Upstream.finiteQPoch x x j)⁻¹ := by
    field_simp [hL, hsj]
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  have hsjn : RNotes.Upstream.finiteQPoch x x (n - j) ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero x hx (n - j)
  have hG : RNotes.Upstream.gaussianBinomial x n j =
      RNotes.Upstream.finiteQPoch x x n /
        (RNotes.Upstream.finiteQPoch x x j * RNotes.Upstream.finiteQPoch x x (n - j)) := by
    rw [eq_div_iff (mul_ne_zero hsj hsjn)]
    rw [← mul_assoc]
    exact t1381_prod_formula x n j hn
  exact hG.symm

end
end RamanujanLostNotebook.PartI


