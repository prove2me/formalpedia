-- Prove2me | solution 1 for RefractedLevy2010.Bridges.localCausalConvolutionContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:04:34.983294+00:00
-- url     : https://prove2.me/submissions/cd87b1c4-9afd-426a-9876-d9f46a3716af

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution (J V : ℝ → ℝ) (hJ : Measurable J) (hnJ : ∀ s, 0 ≤ J s)
    (hiJ : ∀ R : ℝ, 0 ≤ R → IntegrableOn J (Ioc 0 R))
    (hV : ContinuousOn V (Ici 0)) (hV0 : ∀ x : ℝ, x < 0 → V x = 0)
    (hmV : MonotoneOn V (Ici 0)) (hnV : ∀ x, 0 ≤ V x) :
    (∀ x : ℝ, IntegrableOn (fun s => J s * V (x-s)) (Ioi 0)) ∧
    Continuous (fun x => ∫ s in Ioi (0 : ℝ), J s * V (x-s)) := by
  have hVm : Measurable V := by
    have hM := hV.measurable_piecewise continuousOn_const measurableSet_Ici (f := V)
      (g := fun _ : ℝ => (0 : ℝ))
    have hEq : (Ici (0 : ℝ)).piecewise V (fun _ => 0) = V := by
      funext x
      by_cases hx : 0 ≤ x
      · simp [hx]
      · simp [hx,hV0 x (lt_of_not_ge hx)]
    rwa [hEq] at hM
  have hM (x : ℝ) : Measurable (fun s => J s * V (x-s)) :=
    hJ.mul (hVm.comp (measurable_const.sub measurable_id))
  let μ := volume.restrict (Ioi (0 : ℝ))
  let B (R : ℝ) : ℝ → ℝ := (Ioc 0 R).indicator fun s => V R * J s
  have hBI (R : ℝ) (hR : 0 ≤ R) : Integrable (B R) μ :=
    ((integrable_indicator_iff measurableSet_Ioc).2 ((hiJ R hR).const_mul (V R))).restrict
  have hb (x R s : ℝ) (hx : x ≤ R) (hR : 0 ≤ R) (hs : 0 < s) :
      ‖J s * V (x-s)‖ ≤ B R s := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hnJ s) (hnV _))]
    dsimp only [B]
    by_cases hsR : s ≤ R
    · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) R from ⟨hs,hsR⟩)]
      have hVle : V (x-s) ≤ V R := by
        by_cases hxs : 0 ≤ x-s
        · apply hmV (mem_Ici.mpr hxs) (mem_Ici.mpr hR)
          linarith
        · rw [hV0 _ (lt_of_not_ge hxs)]
          exact hnV R
      rw [mul_comm (V R)]
      exact mul_le_mul_of_nonneg_left hVle (hnJ s)
    · have hh : x-s < 0 := sub_neg.mpr (hx.trans_lt (lt_of_not_ge hsR))
      rw [indicator_of_notMem (fun h => hsR h.2),hV0 _ hh,mul_zero]
  have hBnd (x R : ℝ) (hx : x ≤ R) (hR : 0 ≤ R) :
      ∀ᵐ s ∂μ, ‖J s * V (x-s)‖ ≤ B R s :=
    (ae_restrict_iff' measurableSet_Ioi).2 <| Eventually.of_forall fun s hs => hb x R s hx hR hs
  constructor
  · intro x
    let R := max x 0
    exact (hBI R (le_max_right _ _)).mono' (hM x).aestronglyMeasurable
      (hBnd x R (le_max_left _ _) (le_max_right _ _))
  · rw [continuous_iff_continuousAt]
    intro x
    let R := max x 0 + 1
    have hR : 0 ≤ R := by
      dsimp [R]
      linarith [le_max_right x (0 : ℝ)]
    have hxR : x < R := by
      dsimp [R]
      linarith [le_max_left x (0 : ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (B R)
    · exact Eventually.of_forall fun z => (hM z).aestronglyMeasurable
    · filter_upwards [Iio_mem_nhds hxR] with z hz using hBnd z R (le_of_lt hz) hR
    · exact hBI R hR
    · filter_upwards [μ.ae_ne x] with s hs
      have hT : Tendsto (fun t : ℝ => t-s) (𝓝 x) (𝓝 (x-s)) :=
        (continuous_id.sub continuous_const).continuousAt
      by_cases hxs : s < x
      · have hVc := (hV (x-s) (mem_Ici.mpr (sub_pos.mpr hxs).le)).continuousAt
          (Ici_mem_nhds (sub_pos.mpr hxs))
        exact tendsto_const_nhds.mul (Filter.Tendsto.comp hVc hT)
      · have hxs' : x < s := lt_of_le_of_ne (le_of_not_gt hxs) (Ne.symm hs)
        have hz : V (x-s) = 0 := hV0 _ (sub_neg.mpr hxs')
        rw [hz,mul_zero]
        apply tendsto_const_nhds.congr'
        filter_upwards [Iio_mem_nhds hxs'] with z hz
        rw [hV0 _ (sub_neg.mpr hz),mul_zero]
