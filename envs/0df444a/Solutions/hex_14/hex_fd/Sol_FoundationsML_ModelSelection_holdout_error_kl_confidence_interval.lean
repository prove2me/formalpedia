-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_error_kl_confidence_interval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:17:49.031134+00:00
-- url     : https://prove2.me/submissions/706f7d60-264d-47cc-b295-ca59f429dabe

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_bf.hex_a2.Thm_FoundationsML_ModelSelection_holdout_error_kl_test_set_bound
import Theorems.hex_11.hex_dc.Thm_FoundationsML_ModelSelection_holdout_error_kl_test_set_bound_upper
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.MKCAux

lemma emp_eq_ind {X Y : Type*} {m : ℕ} (S : Fin m → X) (c h : X → Y) :
    EmpiricalError S c h =
      (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
  classical
  unfold EmpiricalError
  congr 1
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma emp_meas {X Y : Type*} [MeasurableSpace X] (c h : X → Y)
    (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) :
    Measurable (fun S : Fin m → X => EmpiricalError S c h) := by
  have : (fun S : Fin m → X => EmpiricalError S c h) =
      fun S => (∑ i : Fin m, {x | h x ≠ c x}.indicator (1 : X → ℝ) (S i)) / (m : ℝ) := by
    funext S; exact emp_eq_ind S c h
  rw [this]
  have hf : Measurable ({x | h x ≠ c x}.indicator (1 : X → ℝ)) := measurable_one.indicator hA
  exact (Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))).div_const _

/-- From `P(E) ≥ 1 - η` for a measurable `E` to `P(Eᶜ) ≤ η`. -/
lemma compl_le_of_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (η : ℝ) (hη : 0 ≤ η) (h : 1 - η ≤ (μ E).toReal) :
    μ Eᶜ ≤ ENNReal.ofReal η := by
  rw [prob_compl_eq_one_sub hE, ENNReal.le_ofReal_iff_toReal_le (by simp) hη,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

end FoundationsML.ModelSelection.MKCAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.MKCAux in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (hR0 : 0 < GeneralizationError D c h) (hR1 : GeneralizationError D c h < 1)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h * Real.log (EmpiricalError S c h / GeneralizationError D c h) +
            (1 - EmpiricalError S c h) *
              Real.log ((1 - EmpiricalError S c h) / (1 - GeneralizationError D c h)) ≤
            Real.log (2 / δ) / m}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := GeneralizationError D c h with hR
  set kl : ℝ → ℝ := fun q => q * Real.log (q / R) + (1 - q) * Real.log ((1 - q) / (1 - R))
    with hkl
  have hη : (0 : ℝ) < δ / 2 := by positivity
  have hlog : Real.log (1 / (δ / 2)) = Real.log (2 / δ) := by rw [one_div_div]
  have hr := emp_meas c h hA m
  have hklm : Measurable (fun S : Fin m → X => kl (EmpiricalError S c h)) := by
    simp only [hkl]
    fun_prop
  set E1 := {S : Fin m → X | EmpiricalError S c h ≤ R →
      kl (EmpiricalError S c h) ≤ Real.log (2 / δ) / m} with hE1
  set E2 := {S : Fin m → X | R ≤ EmpiricalError S c h →
      kl (EmpiricalError S c h) ≤ Real.log (2 / δ) / m} with hE2
  have himp : ∀ (P Q : (Fin m → X) → Prop),
      {S | P S → Q S} = {S | P S}ᶜ ∪ {S | Q S} := by
    intro P Q; ext S; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]; tauto
  have hE1m : MeasurableSet E1 := by
    rw [hE1, himp]
    exact (measurableSet_le hr measurable_const).compl.union
      (measurableSet_le hklm measurable_const)
  have hE2m : MeasurableSet E2 := by
    rw [hE2, himp]
    exact (measurableSet_le measurable_const hr).compl.union
      (measurableSet_le hklm measurable_const)
  have h1 := holdout_error_kl_test_set_bound D c h hA m hm hR1 (δ / 2) hη
  have h2 := holdout_error_kl_test_set_bound_upper D c h hA m hm hR0 (δ / 2) hη
  rw [hlog] at h1 h2
  have hc1 := compl_le_of_ge μ E1 hE1m (δ / 2) hη.le (by linarith [h1])
  have hc2 := compl_le_of_ge μ E2 hE2m (δ / 2) hη.le (by linarith [h2])
  apply prob_ge_one_sub_of_compl_le μ _ δ hδ0.le
  have hsub : {S : Fin m → X | kl (EmpiricalError S c h) ≤ Real.log (2 / δ) / m}ᶜ ⊆ E1ᶜ ∪ E2ᶜ := by
    intro S hS
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_union, hE1, hE2] at hS ⊢
    by_contra hno
    push_neg at hno
    rcases le_total (EmpiricalError S c h) R with hle | hge
    · exact hS (hno.1 hle)
    · exact hS (hno.2 hge)
  calc μ {S : Fin m → X | kl (EmpiricalError S c h) ≤ Real.log (2 / δ) / m}ᶜ
      ≤ μ (E1ᶜ ∪ E2ᶜ) := measure_mono hsub
    _ ≤ μ E1ᶜ + μ E2ᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hc1 hc2
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add hη.le hη.le]; congr 1; ring
