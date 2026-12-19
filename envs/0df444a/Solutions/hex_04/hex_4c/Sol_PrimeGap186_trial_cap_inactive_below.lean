-- Prove2me | solution 1 for PrimeGap186.trial_cap_inactive_below
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:15:20.625535+00:00
-- url     : https://prove2.me/submissions/b32c61e2-c6aa-4429-a00b-9884a2a2fbc8

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal
namespace PrimeGap186
namespace AutoCap
abbrev A := FiniteMeasure ℝ
def safe (c : ℝ) (x : A) :=
  (x : Measure ℝ) (Set.Ioi c) = 0 ∨ ENNReal.ofReal c < (x : Measure ℝ) Set.univ
lemma ms (c : ℝ) : MeasurableSet {x | safe c x} :=
  (measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioi).comp
      measurable_subtype_coe) measurable_const).union
    (measurableSet_lt measurable_const ((Measure.measurable_coe MeasurableSet.univ).comp
      measurable_subtype_coe))
lemma emp (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (x : Fin n → ℝ) : safe c (weightedEmpirical n x) := by
  unfold safe weightedEmpirical
  rw [FiniteMeasure.toMeasure_sum]
  simp only [Measure.coe_finsetSum, Finset.sum_apply]
  change (∑ i, ENNReal.ofReal (x i) * Measure.dirac (x i) (Set.Ioi c)) = 0 ∨
    ENNReal.ofReal c < ∑ i, ENNReal.ofReal (x i) * Measure.dirac (x i) Set.univ
  by_cases h : ∃ i, c < x i
  · right
    obtain ⟨i,hi⟩ := h
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i))
    simp [ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hi)]
    exact hi
  · left
    apply Finset.sum_eq_zero
    intro i _
    have hi : x i ∉ Set.Ioi c := fun ht => h ⟨i,ht⟩
    simp [hi]
lemma liftMap {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → A)
    (c : ℝ) (h : ∀ᵐ a ∂μ, safe c (f a)) : ∀ᵐ x ∂μ.map f, safe c x := by
  by_cases hf : AEMeasurable f μ
  · exact (ae_map_iff hf (ms c)).mpr h
  · rw [Measure.map_of_not_aemeasurable hf]
    simp
lemma fragments (c : ℝ) (w : ℤ → A) (h : ∀ i, safe c (w i)) :
    safe c (finiteFragments w) := by
  classical
  let ν := Measure.sum (fun i => (w i : Measure ℝ))
  change safe c (if h : IsFiniteMeasure ν then (⟨ν,h⟩ : FiniteMeasure ℝ) else 0)
  classical
  by_cases hh : IsFiniteMeasure ν
  · erw [dif_pos hh]
    change (Measure.sum (fun i => (w i : Measure ℝ))) (Set.Ioi c) = 0 ∨
      ENNReal.ofReal c < (Measure.sum (fun i => (w i : Measure ℝ))) Set.univ
    rw [Measure.sum_apply _ measurableSet_Ioi, Measure.sum_apply _ MeasurableSet.univ]
    by_cases hz : ∀ i, (w i : Measure ℝ) (Set.Ioi c) = 0
    · left
      simp [hz]
    · obtain ⟨i,hi⟩ := not_forall.mp hz
      exact Or.inr (((h i).resolve_left hi).trans_le (ENNReal.le_tsum i))
  · erw [dif_neg hh]
    left
    simp
lemma law (ζ c : ℝ) (hc : 0 ≤ c) : ∀ᵐ x ∂fragmentLaw ζ, safe c x := by
  apply liftMap
  let μ := fun i => finitePoissonLaw (cappedDyadicIntensity ζ i)
  change ∀ᵐ w ∂Measure.infinitePi μ, safe c (finiteFragments w)
  by_cases H : ∀ i, IsProbabilityMeasure (μ i)
  · let := H
    have hall : ∀ᵐ w ∂Measure.infinitePi μ, ∀ i, safe c (w i) := by
      apply ae_all_iff.mpr
      intro i
      have hi : ∀ᵐ x ∂μ i, safe c x := liftMap _ _ c (ae_of_all _ fun p => emp c hc _ _)
      exact (measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving.ae hi
    filter_upwards [hall] with w hw using fragments c w hw
  · rw [Measure.infinitePi, dif_neg H]
    simp
end AutoCap
end PrimeGap186


open PrimeGap186
theorem solution (j k : ℕ) (h : j < k) :
    trialPhysicalMeasure {x | trialCellIndex x = j ∧
      (x : Measure ℝ) (Set.Ioi ((k : ℝ) * (trialMesh : ℝ))) = 0} =
    trialPhysicalMeasure {x | trialCellIndex x = j} := by
  have hp : 0 < (trialMesh : ℝ) := by norm_num [trialMesh]
  unfold trialPhysicalMeasure
  rw [Measure.smul_apply, Measure.smul_apply]
  congr 1
  apply measure_congr
  filter_upwards [AutoCap.law (trialLargestCap : ℝ) ((k : ℝ) * (trialMesh : ℝ))
    (by positivity)] with x hx
  apply propext
  refine ⟨fun h' => h'.1, fun hj => ⟨hj, ?_⟩⟩
  apply hx.resolve_right
  have hidx : trialCellIndex x < k := by rw [show trialCellIndex x = j from hj]; exact h
  have hm := (div_lt_iff₀ hp).mp ((Nat.floor_lt' (by omega : k ≠ 0)).mp
    (show ⌊(x.mass : ℝ) / (trialMesh : ℝ)⌋₊ < k from hidx))
  rw [← FiniteMeasure.ennreal_mass]
  apply not_lt_of_ge
  simpa using ENNReal.ofReal_le_ofReal hm.le
