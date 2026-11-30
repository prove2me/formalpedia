-- Prove2me | solution 1 for NullConeGravity.area_weighted_capped_clock_floor
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:00:24.756887+00:00
-- url     : https://prove2.me/submissions/0c2011fa-72d3-42b4-ba76-159526131baf

import Theorems.hex_0c.hex_7a.Thm_XerothNullConeClock_capped_clock_from_focusing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set

theorem solution
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (hμ : 0 < μ.real univ) (ε : ℝ) (hε : ε ≤ 1)
    (R : Y → ℝ) (p Q u : Y → ℝ → ℝ) (hR : ∀ y, 0 < R y)
    (hp : ∀ y v, v ∈ Icc ε 1 → 0 < p y v)
    (hQ : ∀ y, ContinuousOn (Q y) (Icc ε 1))
    (hQ₀ : ∀ y v, v ∈ Icc ε 1 → 0 ≤ Q y v)
    (hd : ∀ y v, v ∈ Icc ε 1 → HasDerivAt (fun w => Real.log (p y w)) (-Q y v) v)
    (hu : ∀ y v, v ∈ Icc ε 1 → HasDerivAt (u y) (R y / p y v) v)
    (hRint : Integrable R μ)
    (hAint : Integrable (fun y => R y ^ 2) μ)
    (hUint : Integrable (fun y => R y * (p y ε * (u y 1 - u y ε))) μ) :
    (1 - ε) * Real.sqrt ((∫ y, R y ^ 2 ∂μ) / μ.real univ) ≤
      (∫ y, R y * (p y ε * (u y 1 - u y ε)) ∂μ) / (∫ y, R y ∂μ) := by
  let m := μ.real univ
  let A := ∫ y, R y ^ 2 ∂μ
  let M := ∫ y, R y ∂μ
  let U := ∫ y, R y * (p y ε * (u y 1 - u y ε)) ∂μ
  have hM : 0 < M := by
    have hs : Function.support R = univ := by
      ext y
      simp [Function.mem_support, (hR y).ne']
    apply (integral_pos_iff_support_of_nonneg (fun y => (hR y).le) hRint).2
    rw [hs]
    exact (ENNReal.toReal_pos_iff.mp hμ).1
  have hA : 0 ≤ A := integral_nonneg (fun y => sq_nonneg (R y))
  have hU : (1 - ε) * A ≤ U := by
    rw [show (1 - ε) * A = ∫ y, (1 - ε) * R y ^ 2 ∂μ from
      (integral_const_mul (1 - ε) (fun y => R y ^ 2)).symm]
    apply integral_mono (hAint.const_mul (1 - ε)) hUint
    intro y
    have hlen := (XerothNullConeClock.capped_clock_from_focusing ε 1 (R y)
      hε (hR y) (p y) (Q y) (u y) (hp y) (hQ y) (hQ₀ y) (hd y) (hu y)).2
    calc
      (1 - ε) * R y ^ 2 = R y * (R y * (1 - ε)) := by ring
      _ ≤ R y * (p y ε * (u y 1 - u y ε)) := mul_le_mul_of_nonneg_left hlen (hR y).le
  have variance : 0 ≤ (m * A - M ^ 2) * m := by
    let quadratic := fun y => m ^ 2 * R y ^ 2
    let linear := fun y => (2 * m * M) * R y
    have hquadratic : Integrable quadratic μ := hAint.const_mul _
    have hlinear : Integrable linear μ := hRint.const_mul _
    rw [← show (∫ y, (m * R y - M) ^ 2 ∂μ) = (m * A - M ^ 2) * m by
      calc
        _ = ∫ y, quadratic y - linear y + M ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards with y
          dsimp [quadratic, linear]
          ring
        _ = (∫ y, quadratic y - linear y ∂μ) + (∫ _ : Y, M ^ 2 ∂μ) :=
          integral_add (hquadratic.sub hlinear) (integrable_const (M ^ 2))
        _ = _ := by
          rw [integral_sub hquadratic hlinear]
          change (∫ y, m ^ 2 * R y ^ 2 ∂μ) - (∫ y, (2 * m * M) * R y ∂μ)
            + (∫ _ : Y, M ^ 2 ∂μ) = _
          rw [integral_const_mul, integral_const_mul, integral_const]
          change m ^ 2 * A - (2 * m * M) * M + m * M ^ 2 = _
          ring]
    exact integral_nonneg (fun y => sq_nonneg (m * R y - M))
  have hm : 0 < m := hμ
  have hMSq : M ^ 2 ≤ m * A := sub_nonneg.mp (nonneg_of_mul_nonneg_left variance hm)
  let r := Real.sqrt (A / m)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrA : m * r ^ 2 = A := by
    rw [show r ^ 2 = A / m from Real.sq_sqrt (div_nonneg hA hm.le)]
    field_simp
  have hMr : M ≤ m * r := by
    apply (sq_le_sq₀ hM.le (mul_nonneg hm.le hr)).mp
    rw [show (m * r) ^ 2 = m * A by calc
      _ = m * (m * r ^ 2) := by ring
      _ = _ := by rw [hrA]]
    exact hMSq
  change (1 - ε) * r ≤ U / M
  apply (le_div_iff₀ hM).2
  calc
    (1 - ε) * r * M = (1 - ε) * (r * M) := by ring
    _ ≤ (1 - ε) * (r * (m * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMr hr) (sub_nonneg.mpr hε)
    _ = (1 - ε) * A := by rw [show r * (m * r) = m * r ^ 2 by ring, hrA]
    _ ≤ U := hU
