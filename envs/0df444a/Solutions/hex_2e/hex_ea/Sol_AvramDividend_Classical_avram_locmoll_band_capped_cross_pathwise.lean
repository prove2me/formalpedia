-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_capped_cross_pathwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:06:14.776051+00:00
-- url     : https://prove2.me/submissions/1b65ef88-da0c-4d40-b25d-7a731d1186d4

import Mathlib
import Theorems.hex_03.hex_f1.Thm_AvramDividend_Classical_avram_locmoll_capped_test_global_bounds
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_ff.hex_c9.Thm_AvramDividend_Classical_avram_locmoll_crossing_weighted_difference_limit
import Theorems.hex_3f.hex_42.Thm_AvramDividend_Classical_avram_locmoll_clipped_grid_masked_difference
import Theorems.hex_4a.hex_76.Thm_AvramDividend_Classical_avram_p2_34dbea70_uniform_time_mesh_width_tendsto_zero
import Theorems.hex_09.hex_e1.Thm_AvramDividend_Classical_avram_p2_a_zero_rate_original_cadlag_regular_all_times
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y) (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0) + 1)) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (n + 1),
        ((E (v (i + 1)) - E (v i)) * f (Y (v i)) +
          E (v (i + 1)) * (f (Z i) - f (Y (v i))))
    let Raw : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        E (u (i+1)) * f (x + X.X (u (i+1)) ω - rightLimit D (u i) ω) -
          E (u i) * f (Y (u i)) else 0
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n ω, |Source n ω-Raw n ω| ≤ B) ∧
      (∀ ω, Tendsto (fun n => Source n ω-Raw n ω) atTop (𝓝 0)) := by
  intro f Source Raw
  obtain ⟨hf,M,K,hM,hK,hbound,hLip⟩ := avram_locmoll_capped_test_global_bounds g hg hZero (R+1) (by linarith)
  have hLip' (a b : ℝ) : |f a-f b| ≤ K*|a-b| := by
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hLip a b h
    · rw [abs_sub_comm a b,abs_sub_comm (f a) (f b),abs_of_nonneg (sub_nonneg.mpr h)]
      exact hLip b a h
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
  have hu := (avram_locmoll_band_uniform_grid_properties T.toNNReal id).1
  have he (r : ℝ≥0) : 0 ≤ E r ∧ E r ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le r.2))⟩
  have hEc : Continuous E := by fun_prop
  have hstep (n i : ℕ) : (u n (i+1) : ℝ) = (u n i : ℝ)+(T.toNNReal : ℝ)/((n : ℝ)+1) := by
    dsimp [u]; push_cast; ring
  have hw : Tendsto (fun n : ℕ => (T.toNNReal : ℝ)/((n : ℝ)+1)) atTop (𝓝 0) := by
    have h := NNReal.continuous_coe.continuousAt.tendsto.comp (avram_p2_34dbea70_uniform_time_mesh_width_tendsto_zero T.toNNReal)
    change Tendsto (fun n : ℕ => ((T.toNNReal / ((n : ℝ≥0)+1) : ℝ≥0) : ℝ)) atTop (𝓝 0) at h
    simpa only [NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using h
  have hmesh (ω : Ω) (d : ℝ) (hd : 0 < d) : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (n+1),
      u n i < θ ω → θ ω < u n (i+1) → dist (u n (i+1)) (θ ω) < d := by
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hw d hd
    refine Filter.eventually_atTop.mpr ⟨N,fun n hn i hi hl hr => ?_⟩
    have hh := hN n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hh
    change |(u n (i+1) : ℝ)-(θ ω : ℝ)| < d
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.le))]
    linarith [hstep n i,NNReal.coe_lt_coe.mpr hl]
  have hpath (ω : Ω) := avram_locmoll_crossing_weighted_difference_limit u hu (θ ω) (fun n => n+1)
    (hmesh ω) (fun t => X.X t ω) E (fun t => x-rightLimit D t ω) f
    ((avram_p2_a_zero_rate_original_cadlag_regular_all_times X ω).2 (θ ω)) hEc.continuousWithinAt
    he M K hM hK hbound hLip'
  let Cross : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n+1),
    if u n i < θ ω ∧ θ ω < u n (i+1) then E (θ ω)*f (x-rightLimit D (u n i) ω+X.X (θ ω) ω) -
      E (u n (i+1))*f (x-rightLimit D (u n i) ω+X.X (u n (i+1)) ω) else 0
  have hEq (n : ℕ) (ω : Ω) : Source n ω-Raw n ω = Cross n ω := by
    let F : ℝ≥0 → ℝ≥0 → ℝ := fun a b =>
      E b*f (x+X.X b ω-rightLimit D a ω)-E a*f (x+X.X a ω-rightLimit D a ω)
    have h := avram_locmoll_clipped_grid_masked_difference F (fun _ => sub_self _) (u n) (hu n) (θ ω) (n+1)
    convert h using 1
    · congr 1
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [Source,F,E,u]
      ring
    · apply Finset.sum_congr rfl
      intro i hi
      dsimp [F,Cross]
      split_ifs
      · have ha : ∀ z : ℝ, x+z-rightLimit D (u n i) ω = x-rightLimit D (u n i) ω+z := fun z => by ring
        simp only [ha]
        ring
      · rfl
  refine ⟨2*M,by linarith,fun n ω => ?_,fun ω => ?_⟩
  · rw [hEq]; exact (hpath ω).1 n
  · convert (hpath ω).2 using 1
    funext n
    exact hEq n ω
