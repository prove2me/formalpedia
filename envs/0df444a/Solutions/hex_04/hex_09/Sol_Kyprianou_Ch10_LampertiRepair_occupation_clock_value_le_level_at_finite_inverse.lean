-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.occupation_clock_value_le_level_at_finite_inverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:46:16.683025+00:00
-- url     : https://prove2.me/submissions/fb861105-04d7-498c-9148-437018b13340

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (f : ℝ → Mass) (u : Mass) (a : Time)
    (hI : Clock.inverse (fun t => ∫⁻ v in Icc (0 : ℝ) (t : ℝ), f v ∂(volume : Measure ℝ)) u =
      (a : Mass)) :
    (∫⁻ v in Icc (0 : ℝ) (a : ℝ), f v ∂(volume : Measure ℝ)) ≤ u := by
  let A (t : Time) := ∫⁻ v in Icc (0 : ℝ) (t : ℝ), f v ∂(volume : Measure ℝ)
  let μ : Measure ℝ := volume.withDensity f
  have H (r : ℝ) : μ (Icc 0 r) = ∫⁻ v in Icc (0 : ℝ) r, f v ∂(volume : Measure ℝ) :=
    withDensity_apply _ measurableSet_Icc
  have hBefore (t : Time) (ht : t < a) : A t ≤ u := by
    by_contra! h
    have e : Clock.inverse A u ≤ (t : Mass) :=
      sInf_le ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using h⟩
    rw [hI] at e
    exact ht.not_ge (ENNReal.coe_le_coe.mp e)
  let I := {q : ℚ // (q : ℝ) < (a : ℝ)}
  let B (q : I) := Icc (0 : ℝ) (q.1 : ℝ)
  have hB : Monotone B := fun p q hp => Icc_subset_Icc_right (by exact_mod_cast hp)
  have hEq : Ico (0 : ℝ) (a : ℝ) = ⋃ q : I, B q := by
    ext v
    constructor
    · intro hv
      obtain ⟨q,hv',hq⟩ := exists_rat_btwn hv.2
      exact mem_iUnion.mpr ⟨⟨q,hq⟩,hv.1,hv'.le⟩
    · intro hv
      obtain ⟨q,hv'⟩ := mem_iUnion.mp hv
      exact ⟨hv'.1,hv'.2.trans_lt q.2⟩
  have hS (q : I) : μ (B q) ≤ u := by
    by_cases hq : 0 ≤ (q.1 : ℝ)
    · let r := Real.toNNReal (q.1 : ℝ)
      have hr : (r : ℝ) = (q.1 : ℝ) := Real.coe_toNNReal _ hq
      have hR : r < a := NNReal.coe_lt_coe.mp (hr.symm ▸ q.2)
      change μ (Icc 0 (q.1 : ℝ)) ≤ u
      rw [← hr,H]
      exact hBefore r hR
    · change μ (Icc 0 (q.1 : ℝ)) ≤ u
      rw [Icc_eq_empty hq,measure_empty]
      exact zero_le
  rw [← H, ← measure_congr (Ico_ae_eq_Icc (μ := μ)), hEq,hB.measure_iUnion]
  exact iSup_le hS
