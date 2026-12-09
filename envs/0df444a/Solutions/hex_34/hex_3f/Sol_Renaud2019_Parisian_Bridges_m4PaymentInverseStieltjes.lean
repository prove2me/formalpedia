-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4PaymentInverseStieltjes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:11:22.505377+00:00
-- url     : https://prove2.me/submissions/09f9de84-5446-4147-a02e-f4193bad8cb4

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The nonnegative payment measure of a right-continuous cumulative
record is the pushforward of Lebesgue measure by its strict inverse.
In contrast to the continuous-record form, this includes all atoms,
including a payment at time zero. -/
theorem solution (f : ℝ≥0 → ℝ) (hf : Monotone f)
    (hfc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (μ : Measure ℝ) (hμ0 : μ (Iio (0:ℝ)) = 0)
    (hμC : ∀ t : ℝ≥0, μ (Icc (0:ℝ) (t:ℝ)) = ENNReal.ofReal (f t)) :
    let A (y : ℝ) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : y < f t), (t : ℝ≥0∞)
    let B : Set ℝ := {y | 0 < y ∧ A y < ⊤}
    μ = (volume.restrict B).map (fun y => (A y).toReal) := by
  let A (y : ℝ) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : y < f t), (t : ℝ≥0∞)
  let F (t : ℝ) := f t.toNNReal
  let B : Set ℝ := {y | 0 < y ∧ A y < ⊤}
  let ν := (volume.restrict B).map (fun y => (A y).toReal)
  have hA : Monotone A := by
    intro y z hyz
    exact le_iInf fun t => le_iInf fun hz => iInf_le_of_le t (iInf_le_of_le (hyz.trans_lt hz) le_rfl)
  have hAM : Measurable A := hA.measurable
  have hAF (y : ℝ) (t : ℝ≥0) (hy : y < f t) : A y ≤ (t : ℝ≥0∞) :=
    iInf_le_of_le t (iInf_le_of_le hy le_rfl)
  have hAL (y : ℝ) (t : ℝ≥0) (hy : A y ≤ (t : ℝ≥0∞)) : y ≤ f t := by
    by_contra! hNo
    have H : ∀ᶠ u in 𝓝[>] t, f u < y :=
      ((hfc t).mono Ioi_subset_Ici_self) (Iio_mem_nhds hNo)
    have he : ∀ᶠ u in 𝓝[>] t, t < u := self_mem_nhdsWithin
    obtain ⟨u,hfu,htu⟩ := (H.and he).exists
    have hfA : (u : ℝ≥0∞) ≤ A y := by
      refine le_iInf fun v => le_iInf fun hv => ?_
      exact ENNReal.coe_le_coe.mpr (le_of_not_gt fun h => (hfu.not_ge (hv.le.trans (hf h.le))))
    exact (show (t : ℝ≥0∞) < (u : ℝ≥0∞) from ENNReal.coe_lt_coe.mpr htu).not_ge (hfA.trans hy)
  have hν (t : ℝ) : ν (Iic t) = (if 0 ≤ t then ENNReal.ofReal (F t) else 0) := by
    have hMe : MeasurableSet ((fun y => (A y).toReal) ⁻¹' Iic t) :=
      measurableSet_Iic.preimage hAM.ennreal_toReal
    rw [show ν (Iic t) = (volume.restrict B) ((fun y => (A y).toReal) ⁻¹' Iic t) from
        Measure.map_apply hAM.ennreal_toReal measurableSet_Iic,
      Measure.restrict_apply hMe]
    by_cases ht : 0 ≤ t
    · rw [if_pos ht]
      have hL : Ioo (0 : ℝ) (F t) ⊆ ((fun y => (A y).toReal) ⁻¹' Iic t) ∩ B := by
        intro y hy
        have ha := hAF y t.toNNReal hy.2
        have hfin := ha.trans_lt ENNReal.coe_lt_top
        refine ⟨?_,hy.1,hfin⟩
        change (A y).toReal ≤ t
        exact (ENNReal.toReal_le_toReal (ne_of_lt hfin) ENNReal.coe_ne_top).mpr ha |>.trans_eq (by simp [Real.coe_toNNReal _ ht])
      have hR : ((fun y => (A y).toReal) ⁻¹' Iic t) ∩ B ⊆ Ioc (0 : ℝ) (F t) := by
        intro y hy
        have h1 : (A y).toReal ≤ t := hy.1
        have hf : A y ≠ ⊤ := hy.2.2.ne
        have haa : A y ≤ (t.toNNReal : ℝ≥0∞) :=
          (ENNReal.toReal_le_toReal hf ENNReal.coe_ne_top).mp (by simpa [Real.coe_toNNReal _ ht] using h1)
        exact ⟨hy.2.1,hAL y _ haa⟩
      apply le_antisymm
      · exact (measure_mono hR).trans_eq (by rw [Real.volume_Ioc,sub_zero])
      · rw [←sub_zero (F t),←Real.volume_Ioo]
        exact measure_mono hL
    · have hzero : (fun y => (A y).toReal) ⁻¹' Iic t = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro y hy
        exact ht (ENNReal.toReal_nonneg.trans (show (A y).toReal ≤ t from hy))
      rw [hzero,empty_inter,measure_empty,if_neg ht]
  have hμ (t : ℝ) : μ (Iic t) = (if 0 ≤ t then ENNReal.ofReal (F t) else 0) := by
    by_cases ht : 0 ≤ t
    · rw [if_pos ht]
      have he : μ (Icc (0:ℝ) t) = ENNReal.ofReal (F t) := by
        simpa only [Real.coe_toNNReal _ ht] using hμC t.toNNReal
      have hUnion : Iic t = Icc (0:ℝ) t ∪ Iio 0 := by
        ext u
        simp only [mem_Iic,mem_union,mem_Icc,mem_Iio]
        constructor
        · intro hu
          rcases le_or_gt 0 u with hz | hz
          · exact Or.inl ⟨hz,hu⟩
          · exact Or.inr hz
        · exact fun h => h.elim And.right (fun h => h.le.trans ht)
      apply le_antisymm
      · rw [hUnion]
        exact ((measure_union_le _ _).trans_eq (by rw [hμ0,add_zero,he]))
      · rw [←he]
        exact measure_mono Icc_subset_Iic_self
    · rw [if_neg ht]
      exact measure_mono_null (fun u hu => (show u ≤ t from hu).trans_lt (lt_of_not_ge ht)) hμ0
  have hfin (ρ : Measure ℝ) (hρ : ∀ t : ℝ, ρ (Iic t) =
      (if 0 ≤ t then ENNReal.ofReal (F t) else 0)) : IsLocallyFiniteMeasure ρ := by
    refine ⟨fun t => ⟨Iic (t+1), Iic_mem_nhds (lt_add_one t), ?_⟩⟩
    rw [hρ]
    split <;> simp
  letI : IsLocallyFiniteMeasure μ := hfin μ hμ
  letI : IsLocallyFiniteMeasure ν := hfin ν hν
  change μ = ν
  apply Measure.ext_of_Ioc
  intro a b hab
  have hA0 : μ (Iic a) ≠ ⊤ := by rw [hμ]; split <;> simp
  have hB0 : ν (Iic a) ≠ ⊤ := by rw [hν]; split <;> simp
  rw [←Iic_sdiff_Iic,
    measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic hA0,
    measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic hB0,hμ,hμ,hν,hν]
