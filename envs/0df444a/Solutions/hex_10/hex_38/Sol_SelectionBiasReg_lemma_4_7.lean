-- Prove2me | solution 1 for SelectionBiasReg.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:35:44.587483+00:00
-- url     : https://prove2.me/submissions/079a4978-d96c-4337-a231-2ee8c31df6b9

import Mathlib
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg
namespace TVL

variable {α : Type*} [MeasurableSpace α]

lemma bdd (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove (Set.range fun E : {E : Set α // MeasurableSet E} =>
      |(μ E.1).toReal - (ν E.1).toReal|) := by
  refine ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, ?_⟩
  rintro _ ⟨E, rfl⟩
  have h1 : (μ E.1).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h2 : (ν E.1).toReal ≤ (ν Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h3 : 0 ≤ (μ E.1).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (ν E.1).toReal := ENNReal.toReal_nonneg
  simp only
  rw [abs_le]; constructor <;> linarith

lemma le_tvDist (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {E : Set α}
    (hE : MeasurableSet E) : |(μ E).toReal - (ν E).toReal| ≤ tvDist μ ν :=
  le_ciSup (bdd μ ν) (⟨E, hE⟩ : {E : Set α // MeasurableSet E})

lemma tvDist_le {μ ν : Measure α} {c : ℝ}
    (h : ∀ E, MeasurableSet E → |(μ E).toReal - (ν E).toReal| ≤ c) : tvDist μ ν ≤ c := by
  haveI : Nonempty {E : Set α // MeasurableSet E} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun E => h E.1 E.2

lemma tvDist_nonneg (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ tvDist μ ν :=
  (abs_nonneg _).trans (le_tvDist μ ν MeasurableSet.empty)

lemma tvDist_comm (μ ν : Measure α) : tvDist μ ν = tvDist ν μ := by
  unfold tvDist
  congr 1; funext E; rw [abs_sub_comm]

/-- Hahn-type comparison: `∫ h dD ≤ ∫ h dD' + (D B - D' B)` for some measurable `B`. -/
lemma lintegral_le_add_hahn (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D']
    {h : α → ENNReal} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1) :
    ∃ B, MeasurableSet B ∧ ∫⁻ x, h x ∂D ≤ ∫⁻ x, h x ∂D' + (D B - D' B) := by
  set ν := D + D'
  set f := D.rnDeriv ν
  set g := D'.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have eD : ν.withDensity f = D :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right D')
  have eD' : ν.withDensity g = D' :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right' D)
  set B := {x | g x < f x}
  have hB : MeasurableSet B := measurableSet_lt hg hf
  refine ⟨B, hB, ?_⟩
  have hpt : ∀ x, h x * f x ≤ h x * g x + B.indicator (fun x => f x - g x) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have : f x = g x + (f x - g x) := (add_tsub_cancel_of_le (le_of_lt hx)).symm
      calc h x * f x = h x * g x + h x * (f x - g x) := by rw [← mul_add, ← this]
        _ ≤ h x * g x + (f x - g x) := by
            gcongr
            calc h x * (f x - g x) ≤ 1 * (f x - g x) := by gcongr; exact h1 x
              _ = f x - g x := one_mul _
    · rw [Set.indicator_of_notMem hx, add_zero]
      gcongr; exact not_lt.1 hx
  have hgfin : ∫⁻ x in B, g x ∂ν ≠ ⊤ := by
    rw [← withDensity_apply _ hB, eD']; exact measure_ne_top _ _
  calc ∫⁻ x, h x ∂D = ∫⁻ x, h x * f x ∂ν := by
        rw [← eD, lintegral_withDensity_eq_lintegral_mul _ hf hh]
        congr 1; funext x; simp [mul_comm]
    _ ≤ ∫⁻ x, (h x * g x + B.indicator (fun x => f x - g x) x) ∂ν := lintegral_mono hpt
    _ = ∫⁻ x, h x * g x ∂ν + ∫⁻ x, B.indicator (fun x => f x - g x) x ∂ν :=
        lintegral_add_left (hh.mul hg) _
    _ = ∫⁻ x, h x ∂D' + (D B - D' B) := by
        congr 1
        · rw [← eD', lintegral_withDensity_eq_lintegral_mul _ hg hh]
          congr 1; funext x; simp [mul_comm]
        · rw [lintegral_indicator hB, ← eD, ← eD', withDensity_apply _ hB, withDensity_apply _ hB]
          rw [lintegral_sub hg hgfin ((ae_restrict_iff' hB).2 (ae_of_all _ fun x hx => le_of_lt hx))]

lemma sub_le_tv (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D'] {B : Set α}
    (hB : MeasurableSet B) : D B - D' B ≤ ENNReal.ofReal (tvDist D D') := by
  rw [tsub_le_iff_right]
  have h := le_tvDist D D' hB
  have h' : (D B).toReal ≤ tvDist D D' + (D' B).toReal := by
    have := le_abs_self ((D B).toReal - (D' B).toReal); linarith
  calc D B = ENNReal.ofReal (D B).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (tvDist D D' + (D' B).toReal) := ENNReal.ofReal_le_ofReal h'
    _ = ENNReal.ofReal (tvDist D D') + D' B := by
        rw [ENNReal.ofReal_add (tvDist_nonneg D D') ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma lintegral_le_add_tv (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D']
    {h : α → ENNReal} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1) :
    ∫⁻ x, h x ∂D ≤ ∫⁻ x, h x ∂D' + ENNReal.ofReal (tvDist D D') := by
  obtain ⟨B, hB, hle⟩ := lintegral_le_add_hahn D D' hh h1
  exact hle.trans (by gcongr; exact sub_le_tv D D' hB)

lemma lintegral_ne_top_of_le_one (D : Measure α) [IsFiniteMeasure D] {h : α → ENNReal}
    (h1 : ∀ x, h x ≤ 1) : ∫⁻ x, h x ∂D ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_ne_top D Set.univ) ?_
  calc ∫⁻ x, h x ∂D ≤ ∫⁻ _, 1 ∂D := lintegral_mono h1
    _ = D Set.univ := by simp

/-- `|∫ h dD − ∫ h dD'| ≤ d_TV(D, D')` for measurable `h` with values in `[0, 1]`. -/
lemma abs_lintegral_sub_le_tv (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D']
    {h : α → ENNReal} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1) :
    |(∫⁻ x, h x ∂D).toReal - (∫⁻ x, h x ∂D').toReal| ≤ tvDist D D' := by
  have fA := lintegral_ne_top_of_le_one D h1
  have fB := lintegral_ne_top_of_le_one D' h1
  have a1 := lintegral_le_add_tv D D' hh h1
  have a2 := lintegral_le_add_tv D' D hh h1
  rw [tvDist_comm D' D] at a2
  have b1 := (ENNReal.toReal_le_toReal fA (by finiteness)).2 a1
  have b2 := (ENNReal.toReal_le_toReal fB (by finiteness)).2 a2
  rw [ENNReal.toReal_add fB ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (tvDist_nonneg D D')] at b1
  rw [ENNReal.toReal_add fA ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (tvDist_nonneg D D')] at b2
  rw [abs_le]; constructor <;> linarith

end TVL
end SelectionBiasReg

open SelectionBiasReg SelectionBiasReg.TVL in
theorem solution {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] (D D' : Measure X)
    [IsProbabilityMeasure D] [IsProbabilityMeasure D'] (P : Kernel X Z) [IsMarkovKernel P] :
    tvDist (D.compProd P) (D'.compProd P) = tvDist D D' := by
  apply le_antisymm
  · apply tvDist_le
    intro E hE
    rw [Measure.compProd_apply hE, Measure.compProd_apply hE]
    exact abs_lintegral_sub_le_tv D D' (Kernel.measurable_kernel_prodMk_left hE)
      (fun x => prob_le_one)
  · apply tvDist_le
    intro E hE
    have h1 : (D.compProd P) (E ×ˢ Set.univ) = D E := by
      rw [Measure.compProd_apply_prod hE MeasurableSet.univ]; simp
    have h2 : (D'.compProd P) (E ×ˢ Set.univ) = D' E := by
      rw [Measure.compProd_apply_prod hE MeasurableSet.univ]; simp
    rw [← h1, ← h2]
    exact le_tvDist _ _ (hE.prod MeasurableSet.univ)
