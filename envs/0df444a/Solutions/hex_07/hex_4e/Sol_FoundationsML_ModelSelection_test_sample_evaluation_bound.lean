-- Prove2me | solution 1 for FoundationsML.ModelSelection.test_sample_evaluation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:11.158162+00:00
-- url     : https://prove2.me/submissions/8ce41dde-582e-43a7-a71a-47df57b41334

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_7d.hex_1e.Thm_FoundationsML_ModelSelection_single_hypothesis_two_sided
import Theorems.hex_55.hex_3a.Thm_FoundationsML_ModelSelection_prod_measure_ge_of_sections

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (m1 m2 : ℕ) (hm2 : 0 < m2)
    (g : (Fin m1 → X) → (X → ℝ))
    (hg : ∀ S x, g S x = 1 ∨ g S x = -1) (hg_meas : ∀ S, Measurable (g S))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) |
          |EmpiricalError p.2 c (g p.1) - GeneralizationError D c (g p.1)| ≤
            Real.sqrt (Real.log (2 / δ) / (2 * m2))}).toReal := by
  set μ := Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
  set E := {p : (Fin m1 → X) × (Fin m2 → X) |
          |EmpiricalError p.2 c (g p.1) - GeneralizationError D c (g p.1)| ≤
            Real.sqrt (Real.log (2 / δ) / (2 * m2))} with hE
  have hsec : ∀ S : Fin m1 → X,
      ENNReal.ofReal (1 - δ) ≤ (Measure.pi (fun _ : Fin m2 => D)) (Prod.mk S ⁻¹' E) := by
    intro S
    have h := (single_hypothesis_two_sided D c hc hc_meas (g S) (hg S) (hg_meas S) m2 hm2 δ hδ
      hδ1).2
    have hfin : (Measure.pi (fun _ : Fin m2 => D)) (Prod.mk S ⁻¹' E) ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    refine le_trans h (le_of_eq ?_)
    rfl
  have key := prod_measure_ge_of_sections (Measure.pi (fun _ : Fin m1 => D))
    (Measure.pi (fun _ : Fin m2 => D)) E _ hsec
  rw [measure_univ, mul_one] at key
  have hfin : μ E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc μ E ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 key
