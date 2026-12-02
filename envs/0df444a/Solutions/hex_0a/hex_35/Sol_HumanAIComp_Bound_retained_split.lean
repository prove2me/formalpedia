-- Prove2me | solution 1 for HumanAIComp.Bound.retained_split
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T16:46:16.741457+00:00
-- url     : https://prove2.me/submissions/a5e2af16-b19e-49d4-b50a-1c37859f400d

import Mathlib
import Definitions.hex_59.hex_69.Def_HumanAIComp_Bound_MakarovBound
open MeasureTheory ProbabilityTheory Set Filter HumanAIComp.Bound
open scoped Topology ENNReal

private theorem gap_le (δ : ℝ) (a b : Measure ℝ) (x : ℝ) :
    cdf a x - cdf b (x+δ) ≤ makarovBound δ a b := by
  apply le_ciSup (f := fun x : ℝ => cdf a x - cdf b (x+δ)) _ x
  exact ⟨1,by rintro _ ⟨t,rfl⟩; linarith [cdf_le_one a t,cdf_nonneg b (t+δ)]⟩

private theorem gap_nonneg (δ : ℝ) (a b : Measure ℝ) : 0 ≤ makarovBound δ a b := by
  have lim : Tendsto (fun t : ℝ => cdf a t - cdf b (t+δ)) atTop (𝓝 (1-1)) :=
    (tendsto_cdf_atTop a).sub ((tendsto_cdf_atTop b).comp (tendsto_atTop_add_const_right atTop δ tendsto_id))
  simpa using le_of_tendsto' lim (gap_le δ a b)

/-- Cut at a cumulative mass rather than a sample value: an atom may straddle the cut. -/
private theorem splitAt (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℝ) (h0 : 0 ≤ k) (h1 : k ≤ 1) :
    ∃ bot top : Measure ℝ, bot ≤ μ ∧ top ≤ μ ∧ bot univ = ENNReal.ofReal k ∧
      top univ = ENNReal.ofReal (1-k) ∧ ∀ t : ℝ, bot.real (Iic t) = min (cdf μ t) k ∧
        top.real (Iic t) = max (cdf μ t-k) 0 := by
  let f := cdf μ
  let low : StieltjesFunction ℝ := ⟨fun t => min (f t) k,fun _ _ h => min_le_min_right _ (f.mono h),
    fun x => (f.right_continuous x).min continuousWithinAt_const⟩
  let high : StieltjesFunction ℝ := ⟨fun t => max (f t-k) 0,fun _ _ h => max_le_max_right _ (sub_le_sub_right (f.mono h) _),
    fun x => ((f.right_continuous x).sub continuousWithinAt_const).max continuousWithinAt_const⟩
  have hsum : low + high = f := by
    ext t; change min (f t) k + max (f t - k) 0 = f t; rcases le_total (f t) k with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
  have total : low.measure + high.measure = μ := by rw [← StieltjesFunction.measure_add,hsum,measure_cdf]
  have l0 : Tendsto low atBot (𝓝 0) := by simpa [low,min_eq_left h0] using (tendsto_cdf_atBot μ).min (tendsto_const_nhds (x := k) (f := atBot))
  have l1 : Tendsto low atTop (𝓝 k) := by simpa [low,min_eq_right h1] using (tendsto_cdf_atTop μ).min (tendsto_const_nhds (x := k) (f := atTop))
  have h0' : Tendsto high atBot (𝓝 0) := by simpa [high,max_eq_right (neg_nonpos.mpr h0)] using ((tendsto_cdf_atBot μ).sub_const k).max (tendsto_const_nhds (x := (0:ℝ)) (f := atBot))
  have h1' : Tendsto high atTop (𝓝 (1-k)) := by simpa [high,max_eq_left (sub_nonneg.mpr h1)] using ((tendsto_cdf_atTop μ).sub_const k).max (tendsto_const_nhds (x := (0:ℝ)) (f := atTop))
  refine ⟨low.measure,high.measure,?_,?_,?_,?_,fun t => ?_⟩
  · rw [← total]; exact le_add_of_nonneg_right bot_le
  · rw [← total]; exact le_add_of_nonneg_left bot_le
  · simpa using low.measure_univ l0 l1
  · simpa using high.measure_univ h0' h1'
  · simp only [measureReal_def,low.measure_Iic l0,high.measure_Iic h0',sub_zero]
    exact ⟨ENNReal.toReal_ofReal (le_min (cdf_nonneg μ t) h0),ENNReal.toReal_ofReal (le_max_right _ _)⟩

theorem solution (μa μb : Measure ℝ) [IsProbabilityMeasure μa] [IsProbabilityMeasure μb]
    (δ : ℝ) (hδ : 0 ≤ δ) (hε : makarovBound δ μa μb < 1) :
    ∃ νa νb : Measure ℝ, νa ≤ μa ∧ νb ≤ μb ∧
      νa Set.univ = ENNReal.ofReal (1 - makarovBound δ μa μb) ∧
      νb Set.univ = ENNReal.ofReal (1 - makarovBound δ μa μb) ∧
      ∀ t : ℝ, νa.real (Set.Iic t) = max (cdf μa t - makarovBound δ μa μb) 0 ∧
        νb.real (Set.Iic t) = min (cdf μb t) (1 - makarovBound δ μa μb) := by
  let e := makarovBound δ μa μb
  have he : 0 ≤ e := gap_nonneg ..
  obtain ⟨_,a,_,ha,_,ma,ca⟩ := splitAt μa e he hε.le
  obtain ⟨b,_,hb,_,mb,_,cb⟩ := splitAt μb (1-e) (by dsimp [e]; linarith) (by linarith)
  exact ⟨a,b,ha,hb,ma,mb,fun t => ⟨(ca t).2,(cb t).1⟩⟩
