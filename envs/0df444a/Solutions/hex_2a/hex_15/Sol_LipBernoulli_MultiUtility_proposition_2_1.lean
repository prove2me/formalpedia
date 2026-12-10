-- Prove2me | solution 1 for LipBernoulli.MultiUtility.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T05:21:56.811748+00:00
-- url     : https://prove2.me/submissions/8f2c0fd9-370d-438e-97fd-65913dfe1327

import Mathlib
import Definitions.hex_28.hex_c0.Def_LipBernoulli_MultiUtility_Setting

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace LipBernoulliProp21

private lemma tfae_a_to_b {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ha : ∫⁻ z, edist z.1 z.2 ∂(μ.prod μ) < ∞) :
    ∃ e : X, ∫⁻ x, edist x e ∂μ < ∞ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨x₀, ?_⟩
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  have hμ_pos : 0 < μ Set.univ := by
    rw [pos_iff_ne_zero]
    intro h
    exact hμ0 (Measure.measure_univ_eq_zero.mp h)
  have hunion : (⋃ n : ℕ, {y : X | edist y x₀ ≤ (n : ℝ≥0∞)}) = Set.univ := by
    ext y; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
    refine ⟨n, ?_⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using hn.le)
  have hexN : ∃ N : ℕ, 0 < μ {y : X | edist y x₀ ≤ (N : ℝ≥0∞)} := by
    by_contra h
    push Not at h
    have hzero : ∀ n : ℕ, μ {y : X | edist y x₀ ≤ (n : ℝ≥0∞)} = 0 := fun n =>
      le_antisymm (h n) zero_le
    have huniv0 : μ Set.univ = 0 := by
      rw [← hunion]
      exact measure_iUnion_null hzero
    exact hμ_pos.ne' huniv0
  obtain ⟨N, hN_pos⟩ := hexN
  let B : Set X := {y : X | edist y x₀ ≤ (N : ℝ≥0∞)}
  have hB_meas : MeasurableSet B :=
    measurableSet_le (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable measurable_const
  let g : X × X → ℝ≥0∞ := Set.indicator (Set.univ ×ˢ B) (fun z => edist z.1 x₀ - (N : ℝ≥0∞))
  have hg_le : ∀ z : X × X, g z ≤ edist z.1 z.2 := fun z => by
    dsimp only [g]
    by_cases hz : z ∈ Set.univ ×ˢ B
    · rw [Set.indicator_of_mem hz]
      have hy : edist z.2 x₀ ≤ (N : ℝ≥0∞) := hz.2
      have htri : edist z.1 x₀ ≤ edist z.1 z.2 + edist z.2 x₀ := edist_triangle _ _ _
      exact tsub_le_iff_right.mpr (htri.trans (add_le_add_right hy _))
    · rw [Set.indicator_of_notMem hz]; exact zero_le
  have hg_int : ∫⁻ z, g z ∂(μ.prod μ) = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ) * μ B := by
    have hmeas_f : Measurable (fun x : X => edist x x₀ - (N : ℝ≥0∞)) :=
      ((continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable).sub measurable_const
    have hg_eq : g = fun z : X × X => (edist z.1 x₀ - (N : ℝ≥0∞)) * Set.indicator B (fun _ => (1 : ℝ≥0∞)) z.2 := by
      ext ⟨x, y⟩
      by_cases hy : y ∈ B
      · simp [g, hy]
      · simp [g, hy]
    rw [hg_eq]
    have hprod_meas : Measurable (fun z : X × X =>
        (edist z.1 x₀ - (N : ℝ≥0∞)) * Set.indicator B (fun _ => (1 : ℝ≥0∞)) z.2) :=
      (hmeas_f.comp measurable_fst).mul ((measurable_const.indicator hB_meas).comp measurable_snd)
    rw [lintegral_prod _ hprod_meas.aemeasurable]
    simp_rw [lintegral_const_mul _ (measurable_const.indicator hB_meas),
      lintegral_indicator hB_meas, setLIntegral_const, one_mul,
      lintegral_mul_const _ hmeas_f]
  have hsub_lt : ∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ < ∞ := by
    have hprod_lt : (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ) * μ B < ∞ := by
      rw [← hg_int]
      exact (lintegral_mono hg_le).trans_lt ha
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hN_pos.ne'] at hprod_lt
    exact lt_irrefl ∞ hprod_lt
  have hle_add : ∫⁻ x, edist x x₀ ∂μ ≤ (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ) + (N : ℝ≥0∞) * μ Set.univ := by
    calc ∫⁻ x, edist x x₀ ∂μ
        ≤ ∫⁻ x, ((edist x x₀ - (N : ℝ≥0∞)) + (N : ℝ≥0∞)) ∂μ :=
          lintegral_mono fun x => le_tsub_add
      _ = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ) + ∫⁻ _x, (N : ℝ≥0∞) ∂μ :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂μ) + (N : ℝ≥0∞) * μ Set.univ := by
          rw [lintegral_const]
  exact hle_add.trans_lt (ENNReal.add_lt_top.mpr ⟨hsub_lt, ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (measure_lt_top μ _)⟩)

private lemma tfae_b_to_b' {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (hb : ∃ e : X, ∫⁻ x, edist x e ∂μ < ∞) :
    ∀ e : X, ∫⁻ x, edist x e ∂μ < ∞ := by
  obtain ⟨e₀, he₀⟩ := hb
  intro e
  have hle : ∫⁻ x, edist x e ∂μ ≤ (∫⁻ x, edist x e₀ ∂μ) + edist e₀ e * μ Set.univ := by
    calc ∫⁻ x, edist x e ∂μ
        ≤ ∫⁻ x, (edist x e₀ + edist e₀ e) ∂μ := lintegral_mono fun x => edist_triangle x e₀ e
      _ = (∫⁻ x, edist x e₀ ∂μ) + ∫⁻ _x, edist e₀ e ∂μ := lintegral_add_right _ measurable_const
      _ = (∫⁻ x, edist x e₀ ∂μ) + edist e₀ e * μ Set.univ := by rw [lintegral_const]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨he₀, ENNReal.mul_lt_top (edist_lt_top e₀ e) (measure_lt_top μ _)⟩)

private lemma tfae_b'_to_c {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hb' : ∀ e : X, ∫⁻ x, edist x e ∂μ < ∞) :
    ∀ f : X → ℝ, (∃ L : ℝ≥0, LipschitzWith L f) → Integrable f μ := by
  obtain ⟨e⟩ := ‹Nonempty X›
  rintro f ⟨L, hL⟩
  refine ⟨hL.continuous.measurable.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hle : ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal |f e| * μ Set.univ + (L : ℝ≥0∞) * ∫⁻ x, edist x e ∂μ := by
    have hpt : ∀ x : X, ‖f x‖ₑ ≤ ENNReal.ofReal |f e| + (L : ℝ≥0∞) * edist x e := fun x => by
      have h1 : |f x| ≤ |f e| + (L : ℝ) * dist x e := by
        have hlip := hL.dist_le_mul x e
        rw [Real.dist_eq] at hlip
        have htri : |f x| - |f e| ≤ |f x - f e| := abs_sub_abs_le_abs_sub _ _
        linarith
      calc ‖f x‖ₑ = ENNReal.ofReal |f x| := by rw [Real.enorm_eq_ofReal_abs]
        _ ≤ ENNReal.ofReal (|f e| + (L : ℝ) * dist x e) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal |f e| + ENNReal.ofReal ((L : ℝ) * dist x e) :=
            ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg L.coe_nonneg dist_nonneg)
        _ = ENNReal.ofReal |f e| + (L : ℝ≥0∞) * edist x e := by
            rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← edist_dist]
    have hm : Measurable (fun x : X => edist x e) :=
      (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
    have hmeas_ed : Measurable (fun x : X => (L : ℝ≥0∞) * edist x e) :=
      measurable_const.mul hm
    calc ∫⁻ x, ‖f x‖ₑ ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal |f e| + (L : ℝ≥0∞) * edist x e) ∂μ := lintegral_mono hpt
      _ = (∫⁻ _x, ENNReal.ofReal |f e| ∂μ) + ∫⁻ x, (L : ℝ≥0∞) * edist x e ∂μ :=
          lintegral_add_right _ hmeas_ed
      _ = ENNReal.ofReal |f e| * μ Set.univ + (L : ℝ≥0∞) * ∫⁻ x, edist x e ∂μ := by
          rw [lintegral_const, lintegral_const_mul _ hm]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _),
     ENNReal.mul_lt_top ENNReal.coe_lt_top (hb' e)⟩)

private lemma tfae_c_to_b' {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X)
    (hc : ∀ f : X → ℝ, (∃ L : ℝ≥0, LipschitzWith L f) → Integrable f μ) :
    ∀ e : X, ∫⁻ x, edist x e ∂μ < ∞ := fun e => by
  have hlip : LipschitzWith 1 (fun x : X => dist x e) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq] using abs_dist_sub_le x y e
  have hint := (hc _ ⟨1, hlip⟩).hasFiniteIntegral
  unfold HasFiniteIntegral at hint
  have heq : (fun x : X => ‖dist x e‖ₑ) = fun x : X => edist x e := by
    ext x; rw [Real.enorm_eq_ofReal dist_nonneg, edist_dist]
  rwa [heq] at hint

private lemma tfae_b'_to_a {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hb' : ∀ e : X, ∫⁻ x, edist x e ∂μ < ∞) :
    ∫⁻ z, edist z.1 z.2 ∂(μ.prod μ) < ∞ := by
  obtain ⟨e⟩ := ‹Nonempty X›
  have hm : Measurable (fun x : X => edist x e) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
  have h1 : ∫⁻ z, edist z.1 e ∂(μ.prod μ) = (∫⁻ x, edist x e ∂μ) * μ Set.univ := by
    rw [lintegral_prod (fun z : X × X => edist z.1 e) (hm.comp measurable_fst).aemeasurable]
    simp_rw [lintegral_const, lintegral_mul_const _ hm]
  have h2 : ∫⁻ z, edist z.2 e ∂(μ.prod μ) = μ Set.univ * (∫⁻ y, edist y e ∂μ) := by
    rw [lintegral_prod (fun z : X × X => edist z.2 e) (hm.comp measurable_snd).aemeasurable]
    simp_rw [lintegral_const]; exact mul_comm _ _
  have hle : ∫⁻ z, edist z.1 z.2 ∂(μ.prod μ) ≤
      (∫⁻ x, edist x e ∂μ) * μ Set.univ + μ Set.univ * (∫⁻ y, edist y e ∂μ) := by
    calc ∫⁻ z, edist z.1 z.2 ∂(μ.prod μ)
        ≤ ∫⁻ z, (edist z.1 e + edist z.2 e) ∂(μ.prod μ) :=
          lintegral_mono fun z => by rw [edist_comm z.2 e]; exact edist_triangle z.1 e z.2
      _ = (∫⁻ z, edist z.1 e ∂(μ.prod μ)) + ∫⁻ z, edist z.2 e ∂(μ.prod μ) :=
          lintegral_add_right _ (hm.comp measurable_snd)
      _ = (∫⁻ x, edist x e ∂μ) * μ Set.univ + μ Set.univ * (∫⁻ y, edist y e ∂μ) := by rw [h1, h2]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (hb' e) (measure_lt_top μ _),
     ENNReal.mul_lt_top (measure_lt_top μ _) (hb' e)⟩)

end LipBernoulliProp21

open LipBernoulli.MultiUtility

theorem solution {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    List.TFAE
      [∫⁻ z, edist z.1 z.2 ∂(μ.prod μ) < ∞,
       ∃ e : X, ∫⁻ x, edist x e ∂μ < ∞,
       ∀ e : X, ∫⁻ x, edist x e ∂μ < ∞,
       ∀ f : X → ℝ, (∃ L : ℝ≥0, LipschitzWith L f) → Integrable f μ] := by
  tfae_have 1 → 2 := LipBernoulliProp21.tfae_a_to_b μ
  tfae_have 2 → 3 := LipBernoulliProp21.tfae_b_to_b' μ
  tfae_have 3 → 4 := LipBernoulliProp21.tfae_b'_to_c μ
  tfae_have 4 → 3 := LipBernoulliProp21.tfae_c_to_b' μ
  tfae_have 3 → 1 := LipBernoulliProp21.tfae_b'_to_a μ
  tfae_finish
