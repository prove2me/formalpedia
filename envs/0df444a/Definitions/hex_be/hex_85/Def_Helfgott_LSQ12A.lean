-- Prove2me | Definitions.hex_be.hex_85.Def_Helfgott_LSQ12A
-- name    : Helfgott_LSQ12A
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-06T01:50:04.705483+00:00
-- url     : https://prove2.me/theorems/be85d7a3-3937-56df-8d0c-7fd842c28912
-- title:
--   Mellin core LSQ12A
-- statement:
--   External Lean formalization core, split part.
-- source:
--   calr3/ternary-goldbach, split for compile budget

import Mathlib

set_option maxHeartbeats 0

open scoped BigOperators Classical

open Complex MeasureTheory Set Filter
open scoped Real Topology Interval

namespace TernaryGoldbach.Explicit

/-- `∫_a^b e^{−vu} dv = (e^{−au} − e^{−bu})/u` for `u ≠ 0`. -/
theorem intervalIntegral_exp_neg_mul {u : ℝ} (hu : u ≠ 0) (a b : ℝ) :
    ∫ v in a..b, Real.exp (-(v * u)) = (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u := by
  have hF : ∀ v ∈ [[a, b]], HasDerivAt (fun v => -Real.exp (-(v * u)) / u) (Real.exp (-(v * u))) v := by
    intro v _
    have h1 : HasDerivAt (fun v : ℝ => -(v * u)) (-u) v := by
      have := ((hasDerivAt_id v).mul_const u).neg
      simp only [id, one_mul] at this
      exact this
    have h := (h1.exp.neg).div_const u
    refine h.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun v : ℝ => Real.exp (-(v * u))).intervalIntegrable _ _)]
  ring

theorem integral_exp_neg_mul_Ioi' {v : ℝ} (hv : 0 < v) :
    ∫ u in Ioi (0:ℝ), Real.exp (-(v * u)) = 1 / v := by
  have h := integral_exp_mul_Ioi (a := -v) (by linarith) 0
  simp only [mul_zero, Real.exp_zero, neg_mul] at h
  rw [h]; field_simp

theorem frullani_pt {a b : ℝ} (hab : a ≤ b) : ∀ u ∈ Ioi (0:ℝ),
    (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u = ∫ v in Ioc a b, Real.exp (-(v * u)) := by
  intro u (hu : 0 < u)
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral_exp_neg_mul hu.ne']

theorem frullani_prod {a b : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry fun (u v : ℝ) => Real.exp (-(v * u)))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc a b))) := by
  have hi : Integrable (fun u : ℝ => Real.exp (-(a * u))) (volume.restrict (Ioi 0)) := by
    have := integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
    refine this.congr_fun (fun u _ => by ring_nf) measurableSet_Ioi
  have hb' : Integrable (fun p : ℝ × ℝ => Real.exp (-(a * p.1)) * (1 : ℝ))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc a b))) :=
    Integrable.mul_prod hi (integrable_const (1:ℝ))
  refine hb'.mono' (by fun_prop) ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioc)).2
    (Eventually.of_forall fun p hp => ?_)
  have h1 : 0 < p.1 := hp.1
  have h2 : a < p.2 := hp.2.1
  simp only [Function.uncurry, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_one]
  exact Real.exp_le_exp.2 (by nlinarith)

theorem integrableOn_frullani {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun u => (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u) (Ioi 0) := by
  have h : IntegrableOn (fun u : ℝ => ∫ v in Ioc a b, Real.exp (-(v * u))) (Ioi 0) :=
    (frullani_prod (b := b) ha).integral_prod_left
  exact h.congr_fun (fun u hu => (frullani_pt hab u hu).symm) measurableSet_Ioi

/-- **Frullani**: `∫₀^∞ (e^{−au} − e^{−bu})/u du = log(b/a)` for `0 < a ≤ b`. -/
theorem frullani_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in Ioi (0:ℝ), (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpt := frullani_pt hab
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  rw [integral_integral_swap (frullani_prod ha)]
  rw [setIntegral_congr_fun measurableSet_Ioc fun v (hv : v ∈ Ioc a b) =>
    integral_exp_neg_mul_Ioi' (lt_trans ha hv.1)]
  rw [← intervalIntegral.integral_of_le hab]
  have : ∫ v in a..b, 1 / v = ∫ v in a..b, v⁻¹ := by simp only [one_div]
  rw [this, integral_inv_of_pos ha hb]

/-- **Frullani for `log`**: `∫₀^∞ (e^{−u} − e^{−tu})/u du = log t` for `t > 0`. -/
theorem frullani_log {t : ℝ} (ht : 0 < t) :
    ∫ u in Ioi (0:ℝ), (Real.exp (-u) - Real.exp (-(t * u))) / u = Real.log t := by
  rcases le_total 1 t with h | h
  · have := frullani_of_le one_pos h
    simp only [one_mul, div_one] at this
    exact this
  · have := frullani_of_le ht h
    rw [Real.log_div one_ne_zero ht.ne', Real.log_one, zero_sub] at this
    have e : ∀ u, (Real.exp (-u) - Real.exp (-(t * u))) / u =
        -((Real.exp (-(t * u)) - Real.exp (-(1 * u))) / u) := by intro u; ring_nf
    simp_rw [e, integral_neg, this, neg_neg]

theorem integrableOn_frullani_log {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => (Real.exp (-u) - Real.exp (-(t * u))) / u) (Ioi 0) := by
  rcases le_total 1 t with h | h
  · have := integrableOn_frullani one_pos h
    simpa only [one_mul] using this
  · have := (integrableOn_frullani ht h).neg
    refine this.congr_fun (fun u _ => by simp only [Pi.neg_apply, one_mul]; ring) measurableSet_Ioi

/-- `∫₀^∞ |e^{−u} − e^{−tu}|/u du = |log t|`. -/
theorem integral_abs_frullani {t : ℝ} (ht : 0 < t) :
    ∫ u in Ioi (0:ℝ), |Real.exp (-u) - Real.exp (-(t * u))| / u = |Real.log t| := by
  rcases le_total 1 t with h | h
  · have hpt : ∀ u ∈ Ioi (0:ℝ), |Real.exp (-u) - Real.exp (-(t * u))| / u =
        (Real.exp (-u) - Real.exp (-(t * u))) / u := by
      intro u (hu : 0 < u)
      rw [abs_of_nonneg]
      rw [sub_nonneg]; exact Real.exp_le_exp.2 (by nlinarith)
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, frullani_log ht,
      abs_of_nonneg (Real.log_nonneg h)]
  · have hpt : ∀ u ∈ Ioi (0:ℝ), |Real.exp (-u) - Real.exp (-(t * u))| / u =
        -((Real.exp (-u) - Real.exp (-(t * u))) / u) := by
      intro u (hu : 0 < u)
      rw [abs_of_nonpos, neg_div]
      rw [sub_nonpos]; exact Real.exp_le_exp.2 (by nlinarith)
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_neg, frullani_log ht,
      abs_of_nonpos (Real.log_nonpos ht.le h)]

/-- `|log t| ≤ t + 2/√t`. -/
theorem abs_log_le_add {t : ℝ} (ht : 0 < t) : |Real.log t| ≤ t + 2 * t ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
  rcases le_total 1 t with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have := Real.log_le_sub_one_of_pos ht
    linarith
  · rw [abs_of_nonpos (Real.log_nonpos ht.le h)]
    have h1 := Real.log_le_sub_one_of_pos hs
    rw [Real.log_rpow ht] at h1
    linarith


end TernaryGoldbach.Explicit


