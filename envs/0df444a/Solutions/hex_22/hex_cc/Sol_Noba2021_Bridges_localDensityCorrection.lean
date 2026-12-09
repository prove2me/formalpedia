-- Prove2me | solution 1 for Noba2021.Bridges.localDensityCorrection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:35:45.470713+00:00
-- url     : https://prove2.me/submissions/89b4cbca-f2ae-4ca9-a729-bf20e88d5e52

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem solution (d e c : ℝ → ℝ) (a : ℝ)
    (he : DensityOn d e (Ioi 0))
    (hc : ContinuousOn c (Ioi 0))
    (hae : c =ᵐ[volume.restrict (Ioo (0:ℝ) a)] e) :
    DensityOn d ((Ioo (0:ℝ) a).piecewise c e) (Ioi 0) := by
  classical
  let S := Ioo (0:ℝ) a
  let E := S.piecewise c e
  have hc' : ContinuousOn c S := hc.mono Ioo_subset_Ioi_self
  have hcm : Measurable (S.indicator c) := by
    have H := hc'.measurable_piecewise (g := fun _ : ℝ => (0:ℝ))
      continuousOn_const measurableSet_Ioo
    convert H using 1
    ext x; by_cases h : x ∈ S <;> simp [h]
  have hEm : Measurable E := by
    have H : Measurable (S.piecewise (S.indicator c) e) :=
      Measurable.piecewise measurableSet_Ioo hcm he.1
    convert H using 1
    ext x; by_cases h : x ∈ S <;> simp [E,h]
  have hEq : E =ᵐ[volume] e := by
    have H := (ae_restrict_iff' measurableSet_Ioo).mp hae
    filter_upwards [H] with x hx
    by_cases h : x ∈ S
    · simpa [E,h] using hx h
    · simp [E,h]
  refine ⟨hEm,?_,?_⟩
  · intro x hx
    have hcont : ContinuousAt c x := (hc x hx).continuousAt (isOpen_Ioi.mem_nhds hx)
    have H : {y : ℝ | |c y| < |c x|+1} ∈ 𝓝 x :=
      hcont.abs.eventually_lt continuousAt_const (by linarith)
    obtain ⟨r,hr,hset⟩ := Metric.mem_nhds_iff.mp H
    obtain ⟨s,C,hs,hB⟩ := he.2.1 x hx
    refine ⟨min r s,max (|c x|+1) C,lt_min hr hs,?_⟩
    intro y hy
    have hBall : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      have hy' : x-min r s < y ∧ y < x+min r s := hy.2
      exact ⟨by linarith [hy'.1,min_le_left r s],by linarith [hy'.2,min_le_left r s]⟩
    have hSmall : y ∈ Ioi (0:ℝ) ∩ Ioo (x-s) (x+s) :=
      ⟨hy.1,by constructor <;> linarith [hy.2.1,hy.2.2,min_le_right r s]⟩
    change |E y| ≤ max (|c x|+1) C
    by_cases h : y ∈ S
    · rw [show E y = c y by simp [E,h]]
      exact (hset hBall).le.trans (le_max_left _ _)
    · rw [show E y = e y by simp [E,h]]
      exact (hB y hSmall).trans (le_max_right _ _)
  · intro x hx y hy hxy
    obtain ⟨hi,h⟩ := he.2.2 x hx y hy hxy
    have h' := hEq.filter_mono (ae_mono (Measure.restrict_le_self (s := uIoc x y)))
    exact ⟨hi.congr_ae h'.symm,h.trans (intervalIntegral.integral_congr_ae (hEq.mono fun _ h _ => h.symm))⟩
