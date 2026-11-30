-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.conditionalExpBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:30:30.876654+00:00
-- url     : https://prove2.me/submissions/f7e2a677-456c-449e-88a0-c84371d31439

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- Markov's inequality for the conditional lower tail and zero atom. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (E : Set Ω) (f : Ω → ℝ)
    (hE : NullMeasurableSet E P) (hf : AEMeasurable f P)
    (hn : ∀ᵐ w ∂P, w ∈ E → 0 ≤ f w) (hp : 0 < (P E).toReal) :
    let L := (∫ w in E, Real.exp (-1 * f w) ∂P) / (P E).toReal
    (∀ u : ℝ, 0 ≤ u →
      0 ≤ 1 - (P {w | w ∈ E ∧ u < f w}).toReal / (P E).toReal ∧
      1 - (P {w | w ∈ E ∧ u < f w}).toReal / (P E).toReal ≤ Real.exp u * L) ∧
    (0 ≤ (P {w | w ∈ E ∧ f w = 0}).toReal / (P E).toReal ∧
      (P {w | w ∈ E ∧ f w = 0}).toReal / (P E).toReal ≤ L) := by
  dsimp only
  let ν := P.restrict E
  have hfv : AEMeasurable f ν := hf.mono_measure Measure.restrict_le_self
  have hnv : ∀ᵐ w ∂ν, 0 ≤ f w := (ae_restrict_iff'₀ hE).2 hn
  have hm : AEStronglyMeasurable (fun w => Real.exp (-1 * f w)) ν :=
    (Real.measurable_exp.comp_aemeasurable (hfv.const_mul (-1))).aestronglyMeasurable
  have hi := Integrable.of_bound hm 1 (by
    filter_upwards [hnv] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith))
  have hbound (u : ℝ) :
      (ν {w | f w ≤ u}).toReal ≤ Real.exp u * ∫ w, Real.exp (-1 * f w) ∂ν := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (μ := ν) (Eventually.of_forall fun w => (Real.exp_pos (-1*f w)).le)
      hi (Real.exp (-u))
    have hs : {w | Real.exp (-u) ≤ Real.exp (-1*f w)} = {w | f w ≤ u} := by
      ext w
      simp only [mem_setOf_eq, Real.exp_le_exp]
      constructor <;> intro hw <;> linarith
    rw [hs, Measure.real] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos u).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h'
  have hsub (u : ℝ) :
      1 - (P {w | w ∈ E ∧ u < f w}).toReal / (P E).toReal =
      (ν {w | f w ≤ u}).toReal / (P E).toReal := by
    have ht : NullMeasurableSet {w | u < f w} ν :=
      hfv.nullMeasurableSet_preimage (measurableSet_Ioi (a := u))
    have h := congrArg ENNReal.toReal (measure_add_measure_compl₀ ht)
    rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at h
    have he : {w | u < f w}ᶜ = {w | f w ≤ u} := by ext w; simp
    rw [he] at h
    have hν : ν univ = P E := Measure.restrict_apply_univ E
    rw [hν] at h
    have htail : ν {w | u < f w} = P {w | w ∈ E ∧ u < f w} := by
      dsimp [ν]
      rw [Measure.restrict_apply₀' hE]
      congr 1
      ext w
      simp [and_comm]
    rw [htail] at h
    field_simp [ne_of_gt hp]
    linarith
  constructor
  · intro u hu
    rw [hsub u]
    refine ⟨div_nonneg ENNReal.toReal_nonneg hp.le, ?_⟩
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hbound u) hp.le
  · refine ⟨div_nonneg ENNReal.toReal_nonneg hp.le, ?_⟩
    have he : ν {w | f w = 0} = P {w | w ∈ E ∧ f w = 0} := by
      dsimp [ν]
      rw [Measure.restrict_apply₀' hE]
      congr 1
      ext w
      simp [and_comm]
    rw [← he]
    apply div_le_div_of_nonneg_right _ hp.le
    calc
      _ ≤ (ν {w | f w ≤ 0}).toReal :=
        ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (by
          intro w hw
          exact le_of_eq hw))
      _ ≤ _ := by simpa using hbound 0
