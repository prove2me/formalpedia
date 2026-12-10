-- Prove2me | solution 1 for Mata2024.Bridges.densityExtendConstantAfterBarrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:50:08.324177+00:00
-- url     : https://prove2.me/submissions/ab651f1e-ccd7-40f4-b502-a66c5a6c39ec

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f d : ℝ→ℝ) (b : ℝ) (hb : 0 < b)
    (hD : DensityOn f d (Ioc 0 b))
    (hC : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) b), ContinuousWithinAt d (Ioc 0 b) x)
    (hF : ∀ x ≥ b, f x=f b) :
    ∃ e : ℝ→ℝ, DensityOn f e (Ioi 0) ∧
      (∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ContinuousWithinAt e (Ioi 0) x) ∧
      ∀ x > b, e x=0 := by
  let e (x : ℝ) := if x≤b then d x else 0
  have he (x : ℝ) (hx : x ≤ b) : e x = d x := if_pos hx
  have hhi (x : ℝ) (hx : b < x) : e x = 0 := if_neg hx.not_ge
  have hE : Measurable e := Measurable.ite measurableSet_Iic hD.1 measurable_const
  refine ⟨e,⟨hE,?_,?_⟩,?_,hhi⟩
  · intro x hx
    by_cases h : x ≤ b
    · obtain ⟨ε,C,hε,hB⟩ := hD.2.1 x ⟨hx,h⟩
      refine ⟨ε,max 0 C,hε,?_⟩
      intro y hy
      by_cases hyb : y≤b
      · rw [he y hyb]
        exact (hB y ⟨⟨hy.1,hyb⟩,hy.2⟩).trans (le_max_right _ _)
      · rw [hhi y (lt_of_not_ge hyb),abs_zero]
        exact le_max_left _ _
    · refine ⟨x-b,0,sub_pos.mpr (lt_of_not_ge h),?_⟩
      intro y hy
      have hyb : b < y := by linarith [hy.2.1]
      simp [hhi y hyb]
  · have H (x y : ℝ) (hx : x ∈ Ioc (0:ℝ) b) (hy : y ∈ Ioc (0:ℝ) b) (hxy : x ≤ y) :
        IntervalIntegrable e volume x y ∧ f y-f x = ∫ u in x..y, e u := by
      obtain ⟨hI,hJ⟩ := hD.2.2 x hx y hy hxy
      have EQ : EqOn e d (uIoc x y) := by
        intro u hu
        rw [uIoc_of_le hxy] at hu
        exact he u (hu.2.trans hy.2)
      exact ⟨hI.congr EQ.symm,
        hJ.trans (intervalIntegral.integral_congr_ae (Eventually.of_forall EQ.symm))⟩
    have H' (x y : ℝ) (hx : b ≤ x) (hxy : x ≤ y) :
        IntervalIntegrable e volume x y ∧ (∫ u in x..y, e u)=0 := by
      have EQ : EqOn e (fun _ => 0) (uIoc x y) := by
        intro u hu
        rw [uIoc_of_le hxy] at hu
        exact hhi u (hx.trans_lt hu.1)
      exact ⟨(intervalIntegrable_const (c := (0:ℝ))).congr EQ.symm,
        (intervalIntegral.integral_congr_ae (Eventually.of_forall EQ)).trans (by simp)⟩
    intro x hx y hy hxy
    by_cases hyb : y≤b
    · exact H x y ⟨hx,hxy.trans hyb⟩ ⟨hy,hyb⟩ hxy
    have hy' : b ≤ y := (lt_of_not_ge hyb).le
    by_cases hxb : b ≤ x
    · have J := H' x y hxb hxy
      exact ⟨J.1,by rw [hF x hxb,hF y hy',sub_self,J.2]⟩
    have hx' : x ≤ b := (lt_of_not_ge hxb).le
    have L := H x b ⟨hx,hx'⟩ ⟨hb,le_rfl⟩ hx'
    have R := H' b y le_rfl hy'
    refine ⟨L.1.trans R.1,?_⟩
    linarith [L.2,R.2,hF y hy',intervalIntegral.integral_add_adjacent_intervals L.1 R.1]
  · have hCa := (ae_restrict_iff' measurableSet_Ioc).mp hC
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton b)
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [hCa,hne] with x hc hn hx
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have H : ContinuousAt d x := (hc ⟨hx,hlt.le⟩).continuousAt
        (inter_mem (Ioi_mem_nhds hx) (Iic_mem_nhds hlt))
      apply ContinuousAt.continuousWithinAt
      apply H.congr
      filter_upwards [Iic_mem_nhds hlt] with u hu
      exact (he u hu).symm
    · have H : ContinuousAt (fun _ : ℝ => (0:ℝ)) x := continuousAt_const
      apply ContinuousAt.continuousWithinAt
      apply H.congr
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      exact (hhi u hu).symm
