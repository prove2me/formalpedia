-- Prove2me | solution 1 for UnknownLoads.Refined.cadlag_integrableOn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:41:18.392068+00:00
-- url     : https://prove2.me/submissions/7ac84ecf-289e-40a9-a389-a75ca795e93f

import Mathlib
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load

open MeasureTheory Set Filter Topology

open UnknownLoads.Refined

theorem solution (f : ℝ → ℝ) (T : ℝ) (hf : IsCadlagOn f T) (B : ℝ)
    (hB : ∀ t ∈ Icc 0 T, |f t| ≤ B) : IntegrableOn f (Icc 0 T) := by
  -- right-continuous approximation from the right on dyadic-type grids
  set g : ℕ → ℝ → ℝ := fun k t => f (min T ((⌈((k : ℝ) + 1) * t⌉ : ℝ) / ((k : ℝ) + 1))) with hg
  have hgm : ∀ k, Measurable (g k) := by
    intro k
    have h1 : Measurable (fun t : ℝ => ⌈((k : ℝ) + 1) * t⌉) :=
      Int.measurable_ceil.comp (measurable_const.mul measurable_id)
    exact (measurable_of_countable
      (fun z : ℤ => f (min T ((z : ℝ) / ((k : ℝ) + 1))))).comp h1
  have hlim : ∀ t ∈ Icc 0 T, Tendsto (fun k => g k t) atTop (𝓝 (f t)) := by
    intro t ht
    have hk : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
    have hs1 : ∀ k : ℕ, t ≤ (⌈((k : ℝ) + 1) * t⌉ : ℝ) / ((k : ℝ) + 1) := by
      intro k
      rw [le_div_iff₀ (hk k), mul_comm]
      exact Int.le_ceil _
    have hs2 : ∀ k : ℕ, (⌈((k : ℝ) + 1) * t⌉ : ℝ) / ((k : ℝ) + 1) ≤ t + 1 / ((k : ℝ) + 1) := by
      intro k
      rw [div_le_iff₀ (hk k)]
      have e : (t + 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = ((k : ℝ) + 1) * t + 1 := by
        field_simp
      rw [e]
      exact (Int.ceil_lt_add_one _).le
    rcases eq_or_lt_of_le ht.2 with htT | htT
    · -- `t = T`: the approximants are constant
      have : ∀ k, g k t = f t := by
        intro k
        simp only [hg]
        rw [min_eq_left (htT ▸ hs1 k), htT]
      simp only [this]; exact tendsto_const_nhds
    · have hc := hf.1 t ⟨ht.1, htT⟩
      apply hc.tendsto.comp
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall (fun k => le_min ht.2 (hs1 k))⟩
      have hs : Tendsto (fun k : ℕ => (⌈((k : ℝ) + 1) * t⌉ : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 t) := by
        have hz : Tendsto (fun k : ℕ => t + 1 / ((k : ℝ) + 1)) atTop (𝓝 t) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
          simpa using this.const_add t
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz hs1 hs2
      have h2 : Tendsto (fun x : ℝ => min T x) (𝓝 t) (𝓝 (min T t)) :=
        (continuous_const.min continuous_id).tendsto t
      have := h2.comp hs
      rw [min_eq_right ht.2] at this
      exact this
  have hae : AEStronglyMeasurable f (volume.restrict (Icc 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (hgm k).aestronglyMeasurable) ?_
    exact ae_restrict_of_forall_mem measurableSet_Icc hlim
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := by
    refine ⟨?_⟩; simp
  refine Integrable.of_bound hae B ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc ?_
  intro t ht
  rw [Real.norm_eq_abs]; exact hB t ht
