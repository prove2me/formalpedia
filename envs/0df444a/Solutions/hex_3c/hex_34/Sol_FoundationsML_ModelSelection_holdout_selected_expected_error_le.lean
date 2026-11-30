-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_selected_expected_error_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:50:28.754206+00:00
-- url     : https://prove2.me/submissions/ea19c348-1478-489f-8101-35a8d004ec97

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_15.hex_d1.Thm_FoundationsML_ModelSelection_expected_max_validation_deviation_le
import Theorems.hex_0a.hex_ae.Thm_FoundationsML_ModelSelection_holdout_min_validation_error_optimism

open MeasureTheory

namespace FoundationsML.ModelSelection.EXSAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma emp_mem01 {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 := by
  classical
  refine ⟨by unfold EmpiricalError; positivity, ?_⟩
  unfold EmpiricalError
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

lemma emp_meas {X Y : Type*} [MeasurableSpace X] (c h : X → Y)
    (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) :
    Measurable (fun S : Fin m → X => EmpiricalError S c h) := by
  have : (fun S : Fin m → X => EmpiricalError S c h) = fun S =>
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
    funext S; exact emp_eq_ind S c h
  rw [this]
  refine Measurable.div_const (Finset.measurable_sum _ (fun i _ => ?_)) _
  exact (measurable_one.indicator hA).comp (measurable_pi_apply i)

end FoundationsML.ModelSelection.EXSAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.EXSAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (sel : (Fin m → X) → Fin K) (hsel_meas : Measurable sel)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j)) :
    ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      (⨅ j, GeneralizationError D c (g j)) + Real.sqrt (Real.log K / (2 * m)) := by
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R : Fin K → ℝ := fun j => GeneralizationError D c (g j) with hR
  set E : Fin K → (Fin m → X) → ℝ := fun j S => EmpiricalError S c (g j) with hE
  have hEm : ∀ j, Measurable (E j) := fun j => emp_meas c (g j) (hA j) m
  have hEb : ∀ j S, 0 ≤ E j S ∧ E j S ≤ 1 := fun j S => emp_mem01 S c (g j)
  have hR01 : ∀ j, 0 ≤ R j ∧ R j ≤ 1 := by
    intro j
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  set Mn : (Fin m → X) → ℝ := fun S => ⨅ j, E j S with hMn
  set M : (Fin m → X) → ℝ := fun S => ⨆ j, (R j - E j S) with hM
  have hMnm : Measurable Mn := Measurable.iInf hEm
  have hMm : Measurable M := Measurable.iSup (fun j => measurable_const.sub (hEm j))
  have hMn_eq : ∀ S, Mn S = E (sel S) S := by
    intro S
    apply le_antisymm
    · exact ciInf_le (f := fun j => E j S) (Set.finite_range _).bddBelow (sel S)
    · exact le_ciInf (fun j => hsel S j)
  have hle_M : ∀ S, R (sel S) - E (sel S) S ≤ M S := fun S =>
    le_ciSup (f := fun j => R j - E j S) (Set.finite_range _).bddAbove (sel S)
  have hMb : ∀ S, |M S| ≤ 1 := by
    intro S
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => R j - E j S)
    simp only [hM]; rw [← hj]
    rw [abs_le]; constructor <;> linarith [hEb j S, hR01 j]
  have hMnb : ∀ S, |Mn S| ≤ 1 := by
    intro S; rw [hMn_eq, abs_le]; constructor <;> linarith [hEb (sel S) S]
  have hMint : Integrable M μ :=
    Integrable.of_bound hMm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun S => by rw [Real.norm_eq_abs]; exact hMb S))
  have hMnint : Integrable Mn μ :=
    Integrable.of_bound hMnm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun S => by rw [Real.norm_eq_abs]; exact hMnb S))
  have hRsel_m : Measurable (fun S => R (sel S)) :=
    (Measurable.of_discrete (f := R)).comp hsel_meas
  have hRsel_int : Integrable (fun S => R (sel S)) μ :=
    Integrable.of_bound hRsel_m.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun S => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hR01 (sel S)]))
  have hpt : ∀ S, R (sel S) ≤ M S + Mn S := by
    intro S; have := hle_M S; rw [hMn_eq]; linarith
  have h1 : ∫ S, R (sel S) ∂μ ≤ ∫ S, M S ∂μ + ∫ S, Mn S ∂μ := by
    rw [← integral_add hMint hMnint]
    exact integral_mono hRsel_int (hMint.add hMnint) hpt
  have hMAX := expected_max_validation_deviation_le D c K hK g hA m hm
  have hOPT := (holdout_min_validation_error_optimism D c K hK g hA m hm).1
  show ∫ S, R (sel S) ∂μ ≤ (⨅ j, R j) + Real.sqrt (Real.log K / (2 * m))
  have e1 : ∫ S, M S ∂μ = ∫ S, (⨆ j, (GeneralizationError D c (g j) -
      EmpiricalError S c (g j))) ∂(Measure.pi (fun _ : Fin m => D)) := rfl
  have e2 : ∫ S, Mn S ∂μ = ∫ S, (⨅ j, EmpiricalError S c (g j))
      ∂(Measure.pi (fun _ : Fin m => D)) := rfl
  rw [← e1] at hMAX
  rw [← e2] at hOPT
  linarith
