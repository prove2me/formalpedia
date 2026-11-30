-- Prove2me | solution 1 for FoundationsML.ModelSelection.erm_expected_error_sandwich_strict_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:12:51.309852+00:00
-- url     : https://prove2.me/submissions/09c7fcc2-ad20-4591-bd3a-56c7cb0275d6

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory FoundationsML.ModelSelection

theorem solution :
    ∃ (D : Measure Bool) (_ : IsProbabilityMeasure D) (c : Bool → Bool) (H : Set (Bool → Bool))
      (hERM : (Fin 1 → Bool) → (Bool → Bool)),
      (∀ S, hERM S ∈ H) ∧
      (∀ S, ∀ h ∈ H, EmpiricalError S c (hERM S) ≤ EmpiricalError S c h) ∧
      ∫ S, EmpiricalError S c (hERM S) ∂(Measure.pi (fun _ : Fin 1 => D)) <
        sInf (GeneralizationError D c '' H) ∧
      sInf (GeneralizationError D c '' H) <
        ∫ S, GeneralizationError D c (hERM S) ∂(Measure.pi (fun _ : Fin 1 => D)) := by
  have hp : (2 / 3 : NNReal) ≤ 1 := by
    rw [div_le_one (by norm_num)]; norm_num
  set P := PMF.bernoulli (2 / 3 : NNReal) hp with hP
  set D := P.toMeasure with hD
  have hDt : D {true} = (2 / 3 : NNReal) := by
    rw [hD, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), hP, PMF.bernoulli_apply]
    simp
  have hDf : D {false} = (1 - 2 / 3 : NNReal) := by
    rw [hD, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), hP, PMF.bernoulli_apply]
    simp
  have h13 : ((1 - 2 / 3 : NNReal) : ENNReal).toReal = 1 / 3 := by
    rw [ENNReal.coe_toReal, NNReal.coe_sub hp]; norm_num
  have h23 : ((2 / 3 : NNReal) : ENNReal).toReal = 2 / 3 := by
    rw [ENNReal.coe_toReal]; norm_num
  have hG : ∀ b : Bool, GeneralizationError D id (fun _ => b) = if b then 1 / 3 else 2 / 3 := by
    intro b
    unfold GeneralizationError
    cases b
    · have : {x : Bool | (fun _ => false) x ≠ id x} = {true} := by
        ext x; cases x <;> simp
      rw [this, hDt, h23]; simp
    · have : {x : Bool | (fun _ => true) x ≠ id x} = {false} := by
        ext x; cases x <;> simp
      rw [this, hDf, h13]; simp
  have hemp : ∀ S : Fin 1 → Bool, EmpiricalError S id (fun _ => S 0) = 0 := by
    intro S
    unfold EmpiricalError
    have hc : ∀ i : Fin 1, ¬ ((fun _ => S 0) (S i) ≠ id (S i)) := by
      intro i; fin_cases i; simp
    simp [hc]
  have hInf : sInf (GeneralizationError D id '' {fun _ => true, fun _ => false}) = 1 / 3 := by
    rw [Set.image_pair, hG, hG]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [csInf_pair]; norm_num
  refine ⟨D, inferInstance, id, {fun _ => true, fun _ => false}, fun S => fun _ => S 0,
    ?_, ?_, ?_, ?_⟩
  · intro S
    cases h : S 0 <;> simp [h]
  · intro S h _
    rw [hemp]
    unfold EmpiricalError; positivity
  · simp_rw [hemp]; rw [integral_zero, hInf]; norm_num
  · rw [hInf]
    have hmap : (Measure.pi (fun _ : Fin 1 => D)).map (Function.eval 0) = D := by
      rw [Measure.pi_map_eval]; simp
    have : ∫ S, GeneralizationError D id (fun _ => S 0) ∂(Measure.pi (fun _ : Fin 1 => D)) =
        ∫ b, GeneralizationError D id (fun _ => b) ∂D := by
      have key := integral_map (μ := Measure.pi (fun _ : Fin 1 => D))
        (f := fun b => GeneralizationError D id (fun _ => b))
        (measurable_pi_apply 0).aemeasurable (Measurable.of_discrete).aestronglyMeasurable
      rw [hmap] at key
      exact key.symm
    rw [this]
    simp_rw [hG]
    rw [hD, PMF.integral_eq_sum, Fintype.sum_bool, hP, PMF.bernoulli_apply, PMF.bernoulli_apply]
    simp only [cond_true, cond_false, if_true, Bool.false_eq_true, if_false, smul_eq_mul]
    rw [ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hp]
    norm_num
