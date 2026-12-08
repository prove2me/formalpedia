-- Prove2me | solution 1 for Noba2018.Periodic.closed_stopped_source_mesh_integral_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:24:51.084287+00:00
-- url     : https://prove2.me/submissions/6a500d43-ac94-496d-8fe7-24adaa049d96

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model


open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem finite_source_mesh_integral_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (μ : Measure ℝ≥0)
    [IsFiniteMeasure μ] [SFinite P] (u : ℕ → ℝ≥0) (n : ℕ)
    (F : ℕ → Ω → ℝ) (hF : ∀ i < n, Integrable (F i) P) :
    (∫ p : ℝ≥0 × Ω,
      ∑ i ∈ Finset.range n,
        (Ioc (u i) (u (i+1))).indicator (1 : ℝ≥0 → ℝ) p.1 * F i p.2 ∂(μ.prod P)) =
      ∑ i ∈ Finset.range n, μ.real (Ioc (u i) (u (i+1))) * (∫ ω, F i ω ∂P) := by
  let c := fun i : ℕ => (Ioc (u i) (u (i+1))).indicator (1 : ℝ≥0 → ℝ)
  have hc (i : ℕ) : Integrable (c i) μ := (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have H (i : ℕ) (hi : i ∈ Finset.range n) :
      Integrable (fun p : ℝ≥0×Ω => c i p.1 * F i p.2) (μ.prod P) :=
    (hc i).mul_prod (hF i (Finset.mem_range.1 hi))
  change (∫ p : ℝ≥0 × Ω, ∑ i ∈ Finset.range n, c i p.1 * F i p.2 ∂(μ.prod P)) = _
  rw [integral_finsetSum _ H]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_prod_mul]
  congr 1
  exact integral_indicator_one measurableSet_Ioc

-- Windows start at zero but include their right endpoint and exclude zero
-- itself. The pushforward to nonnegative time has exactly the cell length.

theorem nnreal_physical_window_right_closed_cell_length (H s t : ℝ≥0)
    (hs : s ≤ t) (ht : t ≤ H) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    μ.real (Ioc s t) = (t : ℝ)-(s : ℝ) := by
  let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
  change (μ (Ioc s t)).toReal = _
  have hpre : Real.toNNReal ⁻¹' (Ioc s t) = Ioc (s : ℝ) (t : ℝ) := by
    ext x
    change (s < Real.toNNReal x ∧ Real.toNNReal x ≤ t) ↔ ((s : ℝ) < x ∧ x ≤ (t : ℝ))
    by_cases h : 0 ≤ x
    · simpa only [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ h]
    · have hlt : x < 0 := lt_of_not_ge h
      rw [Real.toNNReal_of_nonpos hlt.le]
      exact ⟨fun h => False.elim ((not_lt_of_ge (zero_le (a := s))) h.1),
        fun h => False.elim ((not_lt_of_ge (le_trans hlt.le s.2)) h.1)⟩
  have hsub : Ioc (s : ℝ) (t : ℝ) ⊆ Ioc (0 : ℝ) (H : ℝ) :=
    fun x hx => ⟨s.2.trans_lt hx.1,hx.2.trans (NNReal.coe_le_coe.2 ht)⟩
  unfold μ
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioc,hpre,
    Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hsub,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.2 hs))]

theorem nnreal_physical_window_ae_closed_and_positive (H : ℝ≥0) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    ∀ᵐ t ∂μ, t ∈ Ioc 0 H := by
  dsimp only
  exact (ae_map_iff (p := fun t => t ∈ Ioc (0 : ℝ≥0) H) measurable_real_toNNReal.aemeasurable
    measurableSet_Ioc).2 (by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc : MeasurableSet (Ioc 0 (H : ℝ)))] with t ht
    change 0 < Real.toNNReal t ∧ Real.toNNReal t ≤ H
    refine ⟨Real.toNNReal_pos.2 ht.1, NNReal.coe_le_coe.1 ?_⟩
    rw [Real.coe_toNNReal _ ht.1.le]
    exact ht.2)

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure (ℝ≥0 × Ω)) [IsFiniteMeasure μ]
    (hPositiveTime : ∀ᵐ p ∂μ, 0 < p.1)
    (θ : Ω → ℝ≥0) (U V : ℝ≥0 → Ω → ℝ) (q R : ℝ) (hq : 0 ≤ q)
    (G : ℝ → ℝ) (hG : ContinuousOn G (Icc 0 R))
    (hBand : ∀ᵐ p ∂μ, ∀ s < θ p.2, U s p.2 ∈ Icc 0 R)
    (hV : ∀ᵐ p ∂μ, Tendsto (U · p.2) (𝓝[<] p.1) (𝓝 (V p.1 p.2)))
    (ℓ : ℕ → ℝ≥0 → ℝ≥0)
    (hStrict : ∀ m t, 0<t → ℓ m t < t)
    (hTime : ∀ t > 0, Tendsto (fun m => ℓ m t) atTop (𝓝[<] t))
    (hStepMeas : ∀ m, AEStronglyMeasurable (fun p : ℝ≥0 × Ω =>
      if ℓ m p.1 < θ p.2 then Real.exp (-q*(ℓ m p.1 : ℝ)) * G (U (ℓ m p.1) p.2)
      else 0) μ) :
    Tendsto (fun m => ∫ p : ℝ≥0 × Ω,
      if ℓ m p.1 < θ p.2 then Real.exp (-q*(ℓ m p.1 : ℝ)) * G (U (ℓ m p.1) p.2)
      else 0 ∂μ) atTop (𝓝 (∫ p : ℝ≥0 × Ω,
        if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2)
        else 0 ∂μ)) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_bound_of_continuousOn hG
  let C := max K 0
  have hC : 0 ≤ C := le_max_right _ _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall hStepMeas) ?_ (integrable_const _) ?_
  · filter_upwards with m
    filter_upwards [hBand] with p hp
    split
    · rename_i h
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      have hE : Real.exp (-q*(ℓ m p.1 : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (ℓ m p.1).2)
      exact (mul_le_mul hE ((hK _ (hp _ h)).trans (le_max_left _ _))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa only [norm_zero] using hC
  · filter_upwards [hPositiveTime,hBand,hV] with p hp hB hL
    have h₀ := hTime p.1 hp
    have h₁ := h₀.mono_right nhdsWithin_le_nhds
    by_cases h : p.1 ≤ θ p.2
    · have hgate (m : ℕ) : ℓ m p.1 < θ p.2 := (hStrict m p.1 hp).trans_le h
      have hState : Tendsto (fun m => U (ℓ m p.1) p.2) atTop (𝓝 (V p.1 p.2)) :=
        hL.comp h₀
      have hmem : ∀ᶠ m in atTop, U (ℓ m p.1) p.2 ∈ Icc 0 R :=
        Eventually.of_forall fun m => hB _ (hgate m)
      have hlim : V p.1 p.2 ∈ Icc 0 R := isClosed_Icc.mem_of_tendsto hState hmem
      have hGlim : Tendsto (fun m => G (U (ℓ m p.1) p.2)) atTop (𝓝 (G (V p.1 p.2))) :=
        (hG _ hlim).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hState,hmem⟩)
      have hd : Continuous (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))) := by fun_prop
      simp only [if_pos h, if_pos (hgate _)]
      exact (hd.continuousAt.tendsto.comp h₁).mul hGlim
    · rw [if_neg h]
      have hE := h₁.eventually (Ioi_mem_nhds (lt_of_not_ge h))
      apply tendsto_const_nhds.congr'
      filter_upwards [hE] with m hm
      exact if_neg (not_lt_of_ge hm.le) |>.symm
