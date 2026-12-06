-- Prove2me | Definitions.hex_3d.hex_57.Def_Kyprianou_Ch09_ClockCountermodel
-- name    : Kyprianou_Ch09_ClockCountermodel
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T18:40:21.10445+00:00
-- url     : https://prove2.me/theorems/3d57770d-4a80-5554-a3f1-5ce2c282a6ba
-- title:
--   Exponential tails with a nonmeasurable observation time
-- statement:
--   A locally artificial measure space where the clock has the intended exponential outer tails, but is not a random variable. It diagnoses the missing measurability hypothesis, not a failure of the mathematical result.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Lévy Processes with Applications, Chapter 9.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09.ClockCountermodel

def Space := ℝ × Bool

def fst (η : Space) : ℝ := η.1

instance : MeasurableSpace Space := (inferInstance : MeasurableSpace ℝ).comap fst

theorem measurable_fst : Measurable fst := comap_measurable fst

def sectionFalse (t : ℝ) : Space := (t, false)

theorem measurable_sectionFalse : Measurable sectionFalse := by
  apply measurable_comap_iff.mpr
  exact measurable_id

noncomputable def ν : Measure Space := (expMeasure 1).map sectionFalse

instance : IsProbabilityMeasure ν := by
  letI := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact Measure.isProbabilityMeasure_map measurable_sectionFalse.aemeasurable

private theorem measure_pullback (s : Set ℝ) (hs : MeasurableSet s) :
    ν (fst ⁻¹' s) = expMeasure 1 s := by
  rw [ν, Measure.map_apply measurable_sectionFalse (measurable_fst hs)]
  rfl

theorem measure_projection (s : Set Space) : ν s = expMeasure 1 (fst '' s) := by
  apply le_antisymm
  · obtain ⟨v, hsv, hvm, hv⟩ := exists_measurable_superset (expMeasure 1) (fst '' s)
    rw [← hv, ← measure_pullback v hvm]
    exact measure_mono (fun x hx => hsv ⟨x, hx, rfl⟩)
  · obtain ⟨v, hsv, hvm, hv⟩ := exists_measurable_superset ν s
    obtain ⟨w, hwm, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hvm
    rw [← hv, measure_pullback w hwm]
    exact measure_mono (by rintro x ⟨η, hη, rfl⟩; exact hsv hη)

noncomputable def clock (η : Space) : WithTop ℝ≥0 :=
  if η.2 then ↑(Real.toNNReal η.1) else ↑(0 : ℝ≥0)

theorem exp_tail (t : ℝ) (ht : 0 ≤ t) :
    expMeasure 1 (Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  letI := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ, ← ofReal_cdf (expMeasure 1) t, cdf_expMeasure_eq zero_lt_one, if_pos ht, one_mul,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  congr 1
  ring

theorem clock_tail (t : ℝ≥0) :
    ν {η : Space | (t : WithTop ℝ≥0) < clock η} =
      ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  rw [measure_projection, ← exp_tail _ t.coe_nonneg]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y, b⟩, h, rfl⟩
    cases b
    · change (t : WithTop ℝ≥0) < (0 : ℝ≥0) at h
      exact False.elim ((not_lt_of_ge (WithTop.coe_le_coe.mpr (show (0 : ℝ≥0) ≤ t from zero_le))) h)
    · change (t : WithTop ℝ≥0) < ↑(Real.toNNReal y) at h
      exact (Real.lt_toNNReal_iff_coe_lt).1 (WithTop.coe_lt_coe.mp h)
  · intro hx
    refine ⟨(x, true), ?_, rfl⟩
    change (t : WithTop ℝ≥0) < ↑(Real.toNNReal x)
    exact WithTop.coe_lt_coe.mpr ((Real.lt_toNNReal_iff_coe_lt).2 hx)

noncomputable def observed (η : Space) : ℝ :=
  if η.2 then (Real.toNNReal η.1 : ℝ) else 0

theorem not_aemeasurable_exp_observed :
    ¬ AEMeasurable (fun η => Real.exp (-observed η)) ν := by
  rintro ⟨g, hg, heq⟩
  have hproj : Ioi (0 : ℝ) ⊆ fst '' {η : Space | ¬ Real.exp (-observed η) = g η} := by
    intro x hx
    change 0 < x at hx
    have hsame : g (x, false) = g (x, true) := by
      obtain ⟨s, _, hs⟩ := MeasurableSpace.measurableSet_comap.mp
        (hg (measurableSet_singleton (g (x, true))))
      have hmem : (⟨x, true⟩ : Space) ∈ fst ⁻¹' s := by
        rw [hs]
        rfl
      have hmem' : (⟨x, false⟩ : Space) ∈ fst ⁻¹' s := hmem
      rwa [hs] at hmem'
    by_cases h : Real.exp (-observed (x, false)) = g (x, false)
    · refine ⟨(x, true), ?_, rfl⟩
      intro ht
      have hzero : 1 = g (x, false) := by simpa [observed] using h
      rw [← hsame, ← hzero, show observed (x, true) = x by
        exact Real.coe_toNNReal x hx.le] at ht
      exact (Real.exp_lt_one_iff.mpr (by linarith : -x < 0)).ne ht
    · exact ⟨(x, false), h, rfl⟩
  have hz := ae_iff.mp heq
  rw [measure_projection] at hz
  have hp := measure_mono (μ := expMeasure 1) hproj
  rw [hz, exp_tail 0 le_rfl] at hp
  simp at hp

theorem exp_observed_integral_dirac_unit
    (mU : MeasurableSpace Unit) :
    ∫ p : Unit × Space, Real.exp (-observed p.2)
      ∂((@Measure.dirac Unit mU ()).prod ν) = 0 := by
  letI : MeasurableSpace Unit := mU
  apply integral_undef
  intro h
  have h' := h.aemeasurable
  rw [Measure.dirac_prod] at h'
  exact not_aemeasurable_exp_observed
    (h'.comp_aemeasurable (measurable_const.prodMk measurable_id).aemeasurable)

end Kyprianou.Ch09.ClockCountermodel


