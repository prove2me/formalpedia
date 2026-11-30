-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_expected_oracle_one_plus_eps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:34.836139+00:00
-- url     : https://prove2.me/submissions/b5a4e4d7-2985-4f2d-af17-4bd4a9694297

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_14.hex_52.Thm_FoundationsML_ModelSelection_srm_inverse_square_penalty_expected_one_plus_eps

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (g : (Fin m1 → X) → ℕ → X → Y)
    (hA : ∀ S1 k, MeasurableSet {x | g S1 k x ≠ c x})
    (hR_meas : ∀ k, Measurable (fun S1 => GeneralizationError D c (g S1 k)))
    (kcv : (Fin m1 → X) → (Fin m2 → X) → ℕ)
    (hkcv_meas : Measurable (fun p : (Fin m1 → X) × (Fin m2 → X) => kcv p.1 p.2))
    (hk1 : ∀ S1 S2, 1 ≤ kcv S1 S2) (ε : ℝ) (hε : 0 < ε)
    (hopt : ∀ S1 S2 k, 1 ≤ k →
      EmpiricalError S2 c (g S1 (kcv S1 S2)) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (kcv S1 S2 : ℝ) ^ 2 / 6) / (2 * ε * m2) ≤
        EmpiricalError S2 c (g S1 k) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / (2 * ε * m2))
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ p, GeneralizationError D c (g p.1 (kcv p.1 p.2))
        ∂(Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))) ≤
      (1 + ε) * ∫ S1, GeneralizationError D c (g S1 k) ∂(Measure.pi (fun _ : Fin m1 => D)) +
        (1 + ε) ^ 2 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / (2 * ε * m2) := by
  set μ1 := Measure.pi (fun _ : Fin m1 => D) with hμ1
  set μ2 := Measure.pi (fun _ : Fin m2 => D) with hμ2
  set C := (1 + ε) ^ 2 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / (2 * ε * m2) with hC
  have hR01 : ∀ (h : X → Y), 0 ≤ GeneralizationError D c h ∧ GeneralizationError D c h ≤ 1 := by
    intro h
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  -- joint measurability of the CV error
  set F : ℕ × (Fin m1 → X) → ℝ := fun q => GeneralizationError D c (g q.2 q.1) with hF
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
    exact srm_inverse_square_penalty_expected_one_plus_eps D c (g S1) (hA S1) m2 hm2 (kcv S1)
      hsm (hk1 S1) ε hε (hopt S1) k hk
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
