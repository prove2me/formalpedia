-- Prove2me | solution 1 for NatInvMeasMWU.acip_of_unif_abs_cont
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:37:48.544747+00:00
-- url     : https://prove2.me/submissions/6667ebdf-afa8-4a4e-bfa1-ed580f4ca32c

import Mathlib

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace NatInvMeasMWU

theorem acip_of_unif_abs_cont' {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (m : Measure Y) [IsFiniteMeasure m] (f : Y → Y) (hf : Continuous f)
    (X : Set Y) (hX0 : m X ≠ 0)
    (hU : ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set Y, MeasurableSet S → m S < η →
      ∀ n : ℕ, m (X ∩ f^[n] ⁻¹' S) ≤ ε) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧ μ ≪ m := by
  classical
  have hXt : m X ≠ ⊤ := measure_ne_top _ _
  let ρ : Measure Y := (m X)⁻¹ • m.restrict X
  have hρ : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel hX0 hXt⟩
  have hfk : ∀ k, Measurable (f^[k]) := fun k => (hf.iterate k).measurable
  let em : ℕ → Measure Y := fun n =>
    ((n : ℝ≥0∞) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), ρ.map (f^[k])
  have em_apply : ∀ n (S : Set Y), MeasurableSet S →
      em n S = ((n : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ρ (f^[k] ⁻¹' S) := by
    intro n S hS
    simp only [em, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
      Measure.map_apply (hfk _) hS]
  have hem_prob : ∀ n, IsProbabilityMeasure (em n) := by
    intro n
    constructor
    rw [em_apply n _ MeasurableSet.univ]
    simp only [Set.preimage_univ, measure_univ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    push_cast
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  let emp : ℕ → ProbabilityMeasure Y := fun n => ⟨em n, hem_prob n⟩
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq emp
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · -- invariance
    refine ⟨hf.measurable, ?_⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map hf.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    let h : Y →ᵇ ℝ := g.compContinuous ⟨f, hf⟩ - g
    have hint : ∀ n, ∫ z, h z ∂(em n) = ((n : ℝ) + 1)⁻¹ *
        ((∫ z, g (f^[n + 1] z) ∂ρ) - ∫ z, g z ∂ρ) := by
      intro n
      simp only [em]
      rw [integral_smul_measure, integral_finsetSum_measure]
      · rw [ENNReal.toReal_inv, smul_eq_mul]
        congr 1
        have : ∀ k ∈ Finset.range (n + 1), ∫ z, h z ∂(ρ.map (f^[k]))
            = (∫ z, g (f^[k + 1] z) ∂ρ) - ∫ z, g (f^[k] z) ∂ρ := by
          intro k _
          rw [integral_map (hfk k).aemeasurable h.continuous.aestronglyMeasurable]
          simp only [h, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
            BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
          have e1 : Integrable (fun x => g (f (f^[k] x))) ρ :=
            (g.compContinuous ⟨fun x => f (f^[k] x), hf.comp (hf.iterate _)⟩).integrable ρ
          have e2 : Integrable (fun x => g (f^[k] x)) ρ :=
            (g.compContinuous ⟨f^[k], hf.iterate _⟩).integrable ρ
          simp only [Function.iterate_succ_apply']
          exact integral_sub e1 e2
        rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun k => ∫ z, g (f^[k] z) ∂ρ) (n + 1)]
        simp
      · intro k _
        exact h.integrable _
    have hbd : ∀ k : ℕ, ‖∫ z, g (f^[k] z) ∂ρ‖ ≤ ‖g‖ := by
      intro k
      refine (norm_integral_le_of_norm_le_const (C := ‖g‖)
        (Eventually.of_forall fun z => g.norm_coe_le_norm _)).trans ?_
      simp
    have hzero : Tendsto (fun n => ∫ z, h z ∂(emp n : Measure Y)) atTop (𝓝 0) := by
      change Tendsto (fun n => ∫ z, h z ∂(em n)) atTop (𝓝 0)
      simp only [hint]
      refine squeeze_zero_norm (a := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (2 * ‖g‖)) (fun n => ?_) ?_
      · rw [norm_mul, norm_inv]
        rw [Real.norm_eq_abs (((n:ℝ) + 1)), abs_of_pos (by positivity)]
        gcongr
        calc _ ≤ ‖∫ z, g (f^[n + 1] z) ∂ρ‖ + ‖∫ z, g z ∂ρ‖ := norm_sub_le _ _
          _ ≤ ‖g‖ + ‖g‖ := add_le_add (hbd _) (by simpa using hbd 0)
          _ = 2 * ‖g‖ := by ring
      · have : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa using this.mul_const (2 * ‖g‖)
    have hcont := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction h).tendsto μ
    have h2 : Tendsto (fun i => ∫ z, h z ∂(emp (φ i) : Measure Y)) atTop
        (𝓝 (∫ z, h z ∂(μ : Measure Y))) := hcont.comp hlim
    have h3 := tendsto_nhds_unique h2 (hzero.comp hφ.tendsto_atTop)
    have : ∫ z, h z ∂(μ : Measure Y) =
        ∫ z, g (f z) ∂(μ : Measure Y) - ∫ z, g z ∂(μ : Measure Y) := by
      simp only [h, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      exact integral_sub ((g.compContinuous ⟨f, hf⟩).integrable _) (g.integrable _)
    linarith
  · -- absolute continuity
    intro N hN
    have key : ∀ ε : ℝ≥0∞, 0 < ε → (μ : Measure Y) N ≤ (m X)⁻¹ * ε := by
      intro ε hε
      obtain ⟨η, hη, hηS⟩ := hU ε hε
      obtain ⟨U, hNU, hUo, hUm⟩ := Set.exists_isOpen_lt_of_lt N η (by rw [hN]; exact hη)
      have hbound : ∀ n, em n U ≤ (m X)⁻¹ * ε := by
        intro n
        rw [em_apply n U hUo.measurableSet]
        have hk : ∀ k ∈ Finset.range (n + 1), ρ (f^[k] ⁻¹' U) ≤ (m X)⁻¹ * ε := by
          intro k _
          simp only [ρ, Measure.smul_apply, smul_eq_mul,
            Measure.restrict_apply (hfk k hUo.measurableSet)]
          gcongr
          rw [Set.inter_comm]
          exact hηS U hUo.measurableSet hUm k
        calc ((n : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ρ (f^[k] ⁻¹' U)
            ≤ ((n : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (m X)⁻¹ * ε := by
              gcongr with k hk'; exact hk k hk'
          _ = (m X)⁻¹ * ε := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
              push_cast
              rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hUo
      calc (μ : Measure Y) N ≤ (μ : Measure Y) U := measure_mono hNU
        _ ≤ atTop.liminf (fun i => ((emp (φ i)) : Measure Y) U) := hl
        _ ≤ (m X)⁻¹ * ε := by
          refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun i => ?_)
          exact hbound (φ i)
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
    have hδX : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) * m X :=
      ENNReal.mul_pos (by exact_mod_cast hδ.ne') hX0
    have := key _ hδX
    rw [mul_comm (δ : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hX0 hXt, one_mul] at this
    simpa using this

end NatInvMeasMWU

open NatInvMeasMWU in
theorem solution {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (m : Measure Y) [IsFiniteMeasure m] (f : Y → Y) (hf : Continuous f)
    (X : Set Y) (hX0 : m X ≠ 0)
    (hU : ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set Y, MeasurableSet S → m S < η →
      ∀ n : ℕ, m (X ∩ f^[n] ⁻¹' S) ≤ ε) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧ μ ≪ m :=
  acip_of_unif_abs_cont' m f hf X hX0 hU
