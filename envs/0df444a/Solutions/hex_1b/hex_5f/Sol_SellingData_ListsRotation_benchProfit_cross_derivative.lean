-- Prove2me | solution 1 for SellingData.ListsRotation.benchProfit_cross_derivative
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:09.602414+00:00
-- url     : https://prove2.me/submissions/7ac49f62-47a7-4deb-b433-53597c07d277

import Mathlib
import Definitions.hex_70.hex_15.Def_SellingData_ListsRotation_Setting

open SellingData.ListsRotation Set

private lemma payoff_by_parts (M : Model) {α x : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo M.vLo M.vHi) :
    M.payoff α x = M.vHi - x - ∫ v in x..M.vHi, M.H v α := by
  have hsub : uIcc x M.vHi ⊆ Icc M.vLo M.vHi := by
    rw [uIcc_of_le hx.2.le]
    exact Icc_subset_Icc hx.1.le le_rfl
  have hderiv : ∀ v ∈ Ioo (min x M.vHi) (max x M.vHi),
      HasDerivAt (fun t => M.H t α) (M.h v α) v := by
    rw [min_eq_left hx.2.le, max_eq_right hx.2.le]
    exact fun v hv => M.H_hasDerivAt α hα v ⟨hx.1.trans hv.1, hv.2⟩
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun v => v - x) (u' := fun _ => 1)
    (v := fun t => M.H t α) (v' := fun t => M.h t α)
    (continuous_id.sub continuous_const).continuousOn ((M.H_cont α hα).mono hsub)
    (fun v _ => (hasDerivAt_id' v).sub_const x) hderiv
    intervalIntegrable_const ((M.h_cont α hα).mono hsub).intervalIntegrable
  simpa only [Model.payoff, M.H_vHi α hα, mul_one, sub_self, zero_mul, sub_zero, one_mul]
    using hparts

theorem solution (M : Model) (θi : ℝ) :
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ c ∈ Set.Ioo M.vLo M.vHi,
      HasDerivAt (fun x => M.benchProfit θi α x) (-(θi * (1 - M.H c α))) c ∧
      HasDerivAt (fun a => -(θi * (1 - M.H c a))) (θi * M.Hα c α) α ∧
      (0 < θi → (c < M.vPlus → 0 < θi * M.Hα c α) ∧ (M.vPlus < c → θi * M.Hα c α < 0)) := by
  intro α hα c hc
  refine ⟨?_, ?_, ?_⟩
  · have hH := M.H_cont α hα
    have hd : HasDerivAt (fun x => ∫ v in x..M.vHi, M.H v α) (-(M.H c α)) c :=
      intervalIntegral.integral_hasDerivAt_left
        ((hH.mono (Icc_subset_Icc hc.1.le le_rfl)).intervalIntegrable_of_Icc hc.2.le)
        ((hH.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo c hc)
        (hH.continuousAt (Icc_mem_nhds hc.1 hc.2))
    have hp : HasDerivAt (fun x => M.payoff α x) (-(1 - M.H c α)) c := by
      rw [show -(1 - M.H c α) = -1 - -(M.H c α) by ring]
      refine (((hasDerivAt_id' c).const_sub M.vHi).sub hd).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
      exact payoff_by_parts M hα hx
    rw [← mul_neg]
    exact (hp.sub_const (M.k α)).const_mul θi
  · have hd := M.H_hasDerivAt_α c ⟨hc.1.le, hc.2.le⟩ α hα
    have hm := ((hd.const_sub 1).const_mul θi).neg
    rw [mul_neg, neg_neg] at hm
    exact hm
  · intro hθ
    exact ⟨fun h => mul_pos hθ ((M.rotation α hα).1 c ⟨hc.1, h⟩),
      fun h => mul_neg_of_pos_of_neg hθ ((M.rotation α hα).2 c ⟨h, hc.2⟩)⟩
