-- Prove2me | solution 1 for DaycareSiblings.processing_rule_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:16:49.293517+00:00
-- url     : https://prove2.me/submissions/55569089-b1d2-4298-a6a3-ed60cc79297e

import Mathlib
import Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports

open MeasureTheory ProbabilityTheory

namespace DaycareMomentAux

variable {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}

lemma integrable_of_bdd (P : Measure[mΩ] Ω) [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : Measurable[mΩ] f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Pull-out property: for a bounded `𝒢`-measurable `h`, `∫ h · E[X | 𝒢] = ∫ h · X`. -/
lemma integral_mul_condExp (h𝒢 : 𝒢 ≤ mΩ) (P : Measure[mΩ] Ω) [IsFiniteMeasure P] {h X : Ω → ℝ}
    (hh : Measurable[𝒢] h) (C : ℝ) (hC : ∀ ω, |h ω| ≤ C) (hX : Integrable X P) :
    ∫ ω, h ω * (P[X | 𝒢]) ω ∂P = ∫ ω, h ω * X ω ∂P := by
  have hint : Integrable (h * X) P :=
    hX.bdd_mul (c := C) (hh.mono h𝒢 le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)
  have h1 : ∫ ω, h ω * (P[X | 𝒢]) ω ∂P = ∫ ω, (P[h * X | 𝒢]) ω ∂P := by
    apply integral_congr_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hh.stronglyMeasurable hint hX] with ω hω
    rw [hω]
    rfl
  rw [h1, integral_condExp h𝒢]
  rfl

lemma abs_indicator_le (A : Set Ω) (ω : Ω) : |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
  by_cases hω : ω ∈ A <;> simp [hω]

/-- Lower moment: if `B ⊆ A` up to a null set then `∫ h (E[1_A|𝒢] − 1_B) ≥ 0`. -/
lemma moment_lower (h𝒢 : 𝒢 ≤ mΩ) (P : Measure[mΩ] Ω) [IsFiniteMeasure P] {h : Ω → ℝ}
    (hh : Measurable[𝒢] h) (hnn : ∀ ω, 0 ≤ h ω) (C : ℝ) (hC : ∀ ω, h ω ≤ C)
    {A B : Set Ω} (hA : MeasurableSet[mΩ] A) (hB : MeasurableSet[mΩ] B) (hBA : P (B \ A) = 0) :
    0 ≤ ∫ ω, h ω * ((P[A.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω -
      B.indicator (fun _ => (1 : ℝ)) ω) ∂P := by
  have hC' : ∀ ω, |h ω| ≤ C := fun ω => by rw [abs_of_nonneg (hnn ω)]; exact hC ω
  have hhm : Measurable[mΩ] h := hh.mono h𝒢 le_rfl
  have iA : Integrable (A.indicator (fun _ => (1 : ℝ))) P :=
    integrable_of_bdd P ((measurable_const).indicator hA) 1 (abs_indicator_le A)
  have iB : Integrable (fun ω => h ω * B.indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_of_bdd P ((measurable_const).indicator hB) 1 (abs_indicator_le B)).bdd_mul
      (c := C) hhm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC' ω)
  have iE : Integrable (fun ω => h ω * (P[A.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω) P :=
    integrable_condExp.bdd_mul (c := C) hhm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC' ω)
  have iA' : Integrable (fun ω => h ω * A.indicator (fun _ => (1 : ℝ)) ω) P :=
    iA.bdd_mul (c := C) hhm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC' ω)
  simp_rw [mul_sub]
  rw [integral_sub iE iB, integral_mul_condExp h𝒢 P hh C hC' iA, ← integral_sub iA' iB]
  apply integral_nonneg_of_ae
  have hae : ∀ᵐ ω ∂P, ω ∉ B \ A := measure_eq_zero_iff_ae_notMem.1 hBA
  filter_upwards [hae] with ω hω
  simp only [Pi.zero_apply, ← mul_sub]
  apply mul_nonneg (hnn ω)
  by_cases hb : ω ∈ B
  · have ha : ω ∈ A := by by_contra ha; exact hω ⟨hb, ha⟩
    simp [ha, hb]
  · by_cases ha : ω ∈ A <;> simp [ha, hb]

/-- Upper moment: if `A ∩ B` is null then `∫ h (1 − 1_B − E[1_A|𝒢]) ≥ 0`. -/
lemma moment_upper (h𝒢 : 𝒢 ≤ mΩ) (P : Measure[mΩ] Ω) [IsFiniteMeasure P] {h : Ω → ℝ}
    (hh : Measurable[𝒢] h) (hnn : ∀ ω, 0 ≤ h ω) (C : ℝ) (hC : ∀ ω, h ω ≤ C)
    {A B : Set Ω} (hA : MeasurableSet[mΩ] A) (hB : MeasurableSet[mΩ] B) (hAB : P (A ∩ B) = 0) :
    0 ≤ ∫ ω, h ω * (1 - B.indicator (fun _ => (1 : ℝ)) ω -
      (P[A.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω) ∂P := by
  have hC' : ∀ ω, |h ω| ≤ C := fun ω => by rw [abs_of_nonneg (hnn ω)]; exact hC ω
  have hhm : Measurable[mΩ] h := hh.mono h𝒢 le_rfl
  have bnd : ∀ᵐ ω ∂P, ‖h ω‖ ≤ C :=
    Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC' ω
  have iA : Integrable (A.indicator (fun _ => (1 : ℝ))) P :=
    integrable_of_bdd P ((measurable_const).indicator hA) 1 (abs_indicator_le A)
  have i1B : Integrable (fun ω => 1 - B.indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_const 1).sub
      (integrable_of_bdd P ((measurable_const).indicator hB) 1 (abs_indicator_le B))
  have iB : Integrable (fun ω => h ω * (1 - B.indicator (fun _ => (1 : ℝ)) ω)) P :=
    i1B.bdd_mul (c := C) hhm.aestronglyMeasurable bnd
  have iE : Integrable (fun ω => h ω * (P[A.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω) P :=
    integrable_condExp.bdd_mul (c := C) hhm.aestronglyMeasurable bnd
  have iA' : Integrable (fun ω => h ω * A.indicator (fun _ => (1 : ℝ)) ω) P :=
    iA.bdd_mul (c := C) hhm.aestronglyMeasurable bnd
  simp_rw [mul_sub (h _) (1 - _) _]
  rw [integral_sub iB iE, integral_mul_condExp h𝒢 P hh C hC' iA, ← integral_sub iB iA']
  apply integral_nonneg_of_ae
  have hae : ∀ᵐ ω ∂P, ω ∉ A ∩ B := measure_eq_zero_iff_ae_notMem.1 hAB
  filter_upwards [hae] with ω hω
  simp only [Pi.zero_apply, ← mul_sub]
  apply mul_nonneg (hnn ω)
  by_cases hb : ω ∈ B
  · have ha : ω ∉ A := fun ha => hω ⟨ha, hb⟩
    simp [ha, hb]
  · by_cases ha : ω ∈ A <;> simp [ha, hb]

end DaycareMomentAux

open DaycareSiblings DaycareMomentAux

theorem solution {Ω D ι : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq D]
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (u : Ω → D × D → ℝ) (hu : ∀ δ, Measurable (fun ω => u ω δ)) (cur : D × D)
    (L₁ L₂ : Ω → List D) (m : Ω → ProcessingRule)
    (hL₁ : @Measurable Ω (List D) _ ⊤ L₁) (hL₂ : @Measurable Ω (List D) _ ⊤ L₂)
    (hm : Measurable m)
    (hA2 : ∀ ω, Assumption2 (u ω) cur (L₁ ω) (L₂ ω) (m ω))
    (d d' : D) (hdd' : d ≠ d')
    (h : Ω → ι → ℝ) (hhmeas : ∀ i, Measurable[𝒢] (fun ω => h ω i))
    (hhnonneg : ∀ ω i, 0 ≤ h ω i) (hhbdd : ∀ i, ∃ C : ℝ, ∀ ω, h ω i ≤ C) :
    (P {ω | u ω cur = u ω (d, d')} = 0 →
      ∀ i, 0 ≤ ∫ ω, h ω i *
        ((P[Set.indicator {ω | u ω (d, d') < u ω cur} (fun _ => (1 : ℝ)) | 𝒢]) ω -
          Set.indicator {ω | jointIndicator (m ω) = 1 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω}
            (fun _ => (1 : ℝ)) ω) ∂P) ∧
    ∀ i, 0 ≤ ∫ ω, h ω i *
      (1 - Set.indicator {ω | jointIndicator (m ω) = 0 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω}
            (fun _ => (1 : ℝ)) ω -
        (P[Set.indicator {ω | u ω (d, d') < u ω cur} (fun _ => (1 : ℝ)) | 𝒢]) ω) ∂P := by
  have hJm : ∀ n : ℕ, MeasurableSet {ω | jointIndicator (m ω) = n ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω} := by
    intro n
    have h1 : MeasurableSet {ω | jointIndicator (m ω) = n} := by
      have : {ω | jointIndicator (m ω) = n} =
          (fun ω => (m ω).1) ⁻¹' {x : JointSplit | (if x = JointSplit.joint then 1 else 0) = n} :=
        rfl
      rw [this]
      exact (measurable_fst.comp hm) (MeasurableSpace.measurableSet_top)
    have h2 : MeasurableSet {ω | d ∈ L₁ ω} := hL₁ (MeasurableSpace.measurableSet_top)
    have h3 : MeasurableSet {ω | d ∈ L₂ ω} := hL₂ (MeasurableSpace.measurableSet_top)
    have h4 : MeasurableSet {ω | d' ∈ L₂ ω} := hL₂ (MeasurableSpace.measurableSet_top)
    exact h1.inter (h2.inter (h3.inter h4))
  have hAm : MeasurableSet {ω | u ω (d, d') < u ω cur} := measurableSet_lt (hu _) (hu _)
  refine ⟨fun htie i => ?_, fun i => ?_⟩
  · obtain ⟨C, hC⟩ := hhbdd i
    apply moment_lower le_rfl P (hhmeas i) (fun ω => hhnonneg ω i) C hC hAm (hJm 1)
    apply measure_mono_null _ htie
    intro ω ⟨hB, hA⟩
    have h := ((hA2 ω) d d' hdd' hB.2.1 hB.2.2.1 hB.2.2.2).1 hB.1
    exact (le_antisymm h (not_lt.1 hA)).symm
  · obtain ⟨C, hC⟩ := hhbdd i
    apply moment_upper le_rfl P (hhmeas i) (fun ω => hhnonneg ω i) C hC hAm (hJm 0)
    apply measure_mono_null _ measure_empty
    intro ω ⟨hA, hB⟩
    have h := ((hA2 ω) d d' hdd' hB.2.1 hB.2.2.1 hB.2.2.2).2 hB.1
    exact absurd hA (not_lt.2 h)
