-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.zero_parameter_initial_time_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:18:43.450485+00:00
-- url     : https://prove2.me/submissions/ec48dec7-b6a7-4098-9de5-81970fbab677

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution
    (U : ℝ → ℝ → ℝ) (G : ℝ → ℝ)
    (h0 : ∀ q ≥ 0, U 0 q = q)
    (hTime : ∀ q > 0, Continuous (fun t => U t q))
    (hSpace : ∀ t ≥ 0, ContinuousWithinAt (U t) (Ici 0) 0)
    (hMono : ∀ t ≥ 0, MonotoneOn (U t) (Ici 0))
    (hPos : ∀ q > 0, ∀ t ≥ 0, 0 < U t q)
    (hODE : ∀ q > 0, ∀ t ≥ 0,
      HasDerivWithinAt (fun s => U s q) (G (U t q)) (Ici 0) t)
    (hG : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0))) :
    HasDerivWithinAt (fun t => U t 0) (G 0) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG (ε/2) (by positivity)
  let b := δ/4
  have hb : 0 < b := by dsimp [b]; positivity
  have hUb : ContinuousAt (fun t => U t b) 0 := (hTime b hb).continuousAt
  obtain ⟨η,hη,hηb⟩ := Metric.continuousAt_iff.mp hUb b hb
  refine ⟨η,hη,?_⟩
  intro t ht htη
  have htpos : 0 < t := ht
  have hclose (q : ℝ) (hq : q ∈ Ioo 0 b) : |(U t q - q) / t - G 0| ≤ ε/2 := by
    have hD (s : ℝ) (hs : s ∈ Ioo 0 t) :
        HasDerivAt (fun z => U z q) (G (U s q)) s :=
      (hODE q hq.1 s hs.1.le).hasDerivAt (mem_of_superset (Ioi_mem_nhds hs.1) Ioi_subset_Ici_self)
    obtain ⟨s,hs,hM⟩ := exists_hasDerivAt_eq_slope (fun z => U z q)
      (fun z => G (U z q)) htpos (hTime q hq.1).continuousOn hD
    have hsη : dist s 0 < η := by
      rw [Real.dist_0_eq_abs, abs_of_pos hs.1]
      exact hs.2.trans_le (by simpa only [Real.dist_0_eq_abs, abs_of_pos htpos] using htη.le)
    have hcloseb := hηb hsη
    rw [h0 b hb.le, Real.dist_eq] at hcloseb
    have hUbδ : U s b < δ := by
      have hh := (abs_lt.mp hcloseb).2
      dsimp [b] at hh
      linarith
    have hUq : 0 < U s q := hPos q hq.1 s hs.1.le
    have hUqδ : dist (U s q) 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hUq]
      exact (hMono s hs.1.le hq.1.le hb.le hq.2.le).trans_lt hUbδ
    have hB := hδG (show U s q ∈ Ioi (0:ℝ) from hUq) hUqδ
    rw [h0 q hq.1.le, sub_zero] at hM
    simpa only [hM, Real.dist_eq] using hB.le
  have hl : Tendsto (fun q => |(U t q - q) / t - G 0|) (𝓝[>] (0:ℝ))
      (𝓝 |(U t 0 - 0) / t - G 0|) := by
    have hLt : Tendsto (U t) (𝓝[>] (0:ℝ)) (𝓝 (U t 0)) :=
      (hSpace t htpos.le).mono Ioi_subset_Ici_self
    exact (((hLt.sub nhdsWithin_le_nhds).div_const t).sub_const (G 0)).abs
  have hh : |(U t 0 - 0) / t - G 0| ≤ ε/2 := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with q hq hqb
    exact hclose q ⟨hq,hqb⟩
  rw [Real.dist_eq, slope_fun_def_field, h0 0 le_rfl]
  simp only [sub_zero] at hh ⊢
  exact hh.trans_lt (by linarith)
