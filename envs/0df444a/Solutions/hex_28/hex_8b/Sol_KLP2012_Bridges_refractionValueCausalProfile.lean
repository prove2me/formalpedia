-- Prove2me | solution 1 for KLP2012.Bridges.refractionValueCausalProfile
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:52:13.836022+00:00
-- url     : https://prove2.me/submissions/3234ca43-2c82-47c9-b139-4becca29e7b8

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_b7.hex_8c.Thm_KLP2012_Bridges_valueBelowThreshold
open MeasureTheory Set Filter KLP2012
open scoped NNReal Topology
noncomputable section

theorem solution (W V : ℝ → ℝ) (q δ r b : ℝ) (hb : 0<b)
    (hV0 : ∀ x<0,V x=0) (hVc : ContinuousOn V (Ici 0))
    (hWc : ContinuousOn (deriv W) (Ioi 0))
    (hFit : deriv W b=hFunction V W q δ r b) (hH : hFunction V W q δ r b≠0) :
    let H := hFunction V W q δ r b
    let f (t : ℝ) := deriv W (b+t)-H
    ∀ x : ℝ,refractionValue V W q δ r b x=
      W x/H+δ/H*(∫ y in Ioi (0:ℝ),V y*f (max (x-b-y) 0)) := by
  intro H f x
  have hf0 : f 0=0 := by simp only [f,add_zero,show deriv W b=H from hFit,sub_self]
  by_cases Hx : x≤b
  · rw [KLP2012.Bridges.valueBelowThreshold W V q δ r b x hV0 Hx]
    have hh : (∫ y in Ioi (0:ℝ),V y*f (max (x-b-y) 0))=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
      rw [max_eq_right (by linarith [mem_Ioi.mp hy]),hf0,mul_zero]
      rfl
    rw [hh,mul_zero,add_zero]
  · have hbx : b<x := lt_of_not_ge Hx
    have ht : 0≤x-b := sub_nonneg.mpr hbx.le
    have hCut : (∫ y in Ioi (0:ℝ),V y*f (max (x-b-y) 0))=
        ∫ y in (0:ℝ)..(x-b),V y*f (x-b-y) := by
      rw [intervalIntegral.integral_of_le ht]
      calc
        _ = ∫ y in Ioc (0:ℝ) (x-b),V y*f (max (x-b-y) 0) := by
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
          intro y hy
          have h : x-b≤y := le_of_not_gt (fun H=>hy.2 ⟨hy.1,H.le⟩)
          rw [max_eq_right (sub_nonpos.mpr h),hf0,mul_zero]
        _ = _ := setIntegral_congr_fun measurableSet_Ioc (fun y hy=>by rw [max_eq_left (sub_nonneg.mpr hy.2)])
    have hE : (∫ y in (0:ℝ)..(x-b),V y*f (x-b-y))=
        ∫ y in b..x,V (x-y)*(deriv W y-H) := by
      let J (y : ℝ) := V (x-y)*(deriv W y-H)
      have E : (fun y=>V y*f (x-b-y))=fun y=>J (x-y) := by
        funext y
        simp only [J,f,sub_sub_cancel,show b+(x-b-y)=x-y by ring]
      rw [E,intervalIntegral.integral_comp_sub_left,sub_zero,show x-(x-b)=b by ring]
    have hI : IntervalIntegrable (fun y=>V (x-y)) volume b x := by
      apply ContinuousOn.intervalIntegrable_of_Icc hbx.le
      exact hVc.comp (continuous_const.sub continuous_id).continuousOn
        (fun y hy=>sub_nonneg.mpr hy.2)
    have hA : IntervalIntegrable (fun y=>V (x-y)*deriv W y) volume b x := by
      apply ContinuousOn.intervalIntegrable_of_Icc hbx.le
      exact (hVc.comp (continuous_const.sub continuous_id).continuousOn
        (fun y hy=>sub_nonneg.mpr hy.2)).mul
        (hWc.mono fun y hy=>hb.trans_le hy.1)
    have eI : (∫ y in b..x,V (x-y))=∫ y in (0:ℝ)..(x-b),V y := by
      rw [intervalIntegral.integral_comp_sub_left,sub_self]
    rw [hCut,hE]
    simp_rw [mul_sub,mul_comm _ H]
    rw [intervalIntegral.integral_sub hA (hI.const_mul H),intervalIntegral.integral_const_mul,eI]
    change -δ*(∫ y in (0:ℝ)..(x-b),V y)+(W x+δ*(∫ y in b..x,V (x-y)*deriv W y))/H=_
    have H0 : H≠0 := hH
    field_simp
    ring
