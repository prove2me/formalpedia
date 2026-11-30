-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_finite_grid_expected_one_plus_eps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:26.531598+00:00
-- url     : https://prove2.me/submissions/3f8567be-9df0-4d50-9a24-a778c31ea692

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_9f.hex_f3.Thm_FoundationsML_ModelSelection_holdout_selection_expected_one_plus_eps

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (K : ℕ) (g : (Fin m1 → X) → Fin K → X → Y)
    (hA : ∀ S1 j, MeasurableSet {x | g S1 j x ≠ c x})
    (hR_meas : ∀ j, Measurable (fun S1 => GeneralizationError D c (g S1 j)))
    (kcv : (Fin m1 → X) → (Fin m2 → X) → Fin K)
    (hkcv_meas : Measurable (fun p : (Fin m1 → X) × (Fin m2 → X) => kcv p.1 p.2))
    (hsel : ∀ S1 S2 j, EmpiricalError S2 c (g S1 (kcv S1 S2)) ≤ EmpiricalError S2 c (g S1 j))
    (ε : ℝ) (hε : 0 < ε) (k : Fin K) :
    ∫ p, GeneralizationError D c (g p.1 (kcv p.1 p.2))
        ∂(Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))) ≤
      (1 + ε) * ∫ S1, GeneralizationError D c (g S1 k) ∂(Measure.pi (fun _ : Fin m1 => D)) +
        (1 + ε) ^ 2 * Real.log K / (2 * ε * m2) := by
  set μ1 := Measure.pi (fun _ : Fin m1 => D) with hμ1
  set μ2 := Measure.pi (fun _ : Fin m2 => D) with hμ2
  set C := (1 + ε) ^ 2 * Real.log K / (2 * ε * m2) with hC
  have hR01 : ∀ (h : X → Y), 0 ≤ GeneralizationError D c h ∧ GeneralizationError D c h ≤ 1 := by
    intro h
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  -- joint measurability of the CV error
  set F : Fin K × (Fin m1 → X) → ℝ := fun q => GeneralizationError D c (g q.2 q.1) with hF
  have hFm : Measurable F := measurable_from_prod_countable_right (fun j => hR_meas j)
  have hΦm : Measurable (fun p : (Fin m1 → X) × (Fin m2 → X) =>
      GeneralizationError D c (g p.1 (kcv p.1 p.2))) :=
    hFm.comp (hkcv_meas.prodMk measurable_fst)
  have hΦint : Integrable (fun p : (Fin m1 → X) × (Fin m2 → X) =>
      GeneralizationError D c (g p.1 (kcv p.1 p.2))) (μ1.prod μ2) := by
    refine Integrable.of_bound hΦm.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hR01 (g p.1 (kcv p.1 p.2))]
  -- conditional bound for each training sample
  have hsec : ∀ S1, ∫ S2, GeneralizationError D c (g S1 (kcv S1 S2)) ∂μ2 ≤
      (1 + ε) * GeneralizationError D c (g S1 k) + C := by
    intro S1
    have hsm : Measurable (kcv S1) := hkcv_meas.comp measurable_prodMk_left
    exact holdout_selection_expected_one_plus_eps D c K (g S1) (hA S1) m2 hm2 (kcv S1) hsm
      (hsel S1) ε hε k
  have hRint : Integrable (fun S1 => GeneralizationError D c (g S1 k)) μ1 := by
    refine Integrable.of_bound (hR_meas k).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro S1; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hR01 (g S1 k)]
  rw [integral_prod _ hΦint]
  calc ∫ S1, ∫ S2, GeneralizationError D c (g (S1, S2).1 (kcv (S1, S2).1 (S1, S2).2)) ∂μ2 ∂μ1
      ≤ ∫ S1, ((1 + ε) * GeneralizationError D c (g S1 k) + C) ∂μ1 :=
        integral_mono hΦint.integral_prod_left ((hRint.const_mul _).add (integrable_const C))
          (fun S1 => hsec S1)
    _ = (1 + ε) * ∫ S1, GeneralizationError D c (g S1 k) ∂μ1 + C := by
        rw [integral_add (hRint.const_mul _) (integrable_const C), integral_const_mul,
          integral_const]
        simp [measureReal_def]
