-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_inverse_square_penalty_one_plus_eps_oracle_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:41:38.615134+00:00
-- url     : https://prove2.me/submissions/1b863001-b159-4718-b4db-e7e7132b6853

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_31.hex_44.Thm_FoundationsML_ModelSelection_srm_inverse_square_penalty_one_plus_eps_bound
import Theorems.hex_55.hex_3a.Thm_FoundationsML_ModelSelection_prod_measure_ge_of_sections

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (g : (Fin m1 → X) → ℕ → X → Y)
    (hA : ∀ S1 k, MeasurableSet {x | g S1 k x ≠ c x})
    (kcv : (Fin m1 → X) → (Fin m2 → X) → ℕ) (hk1 : ∀ S1 S2, 1 ≤ kcv S1 S2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hopt : ∀ S1 S2 k, 1 ≤ k →
      EmpiricalError S2 c (g S1 (kcv S1 S2)) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (kcv S1 S2 : ℝ) ^ 2 / 6) / (2 * ε * m2) ≤
        EmpiricalError S2 c (g S1 k) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / (2 * ε * m2))
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤
            (1 + ε) ^ 2 * GeneralizationError D c (g p.1 k) +
              (1 + ε) * (3 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / (3 * δ)) / (2 * ε * m2)}).toReal := by
  set ν := Measure.pi (fun _ : Fin m2 => D) with hν
  set μ := Measure.prod (Measure.pi (fun _ : Fin m1 => D)) ν with hμ
  set E := {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤
            (1 + ε) ^ 2 * GeneralizationError D c (g p.1 k) +
              (1 + ε) * (3 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / (3 * δ)) / (2 * ε * m2)}
    with hE
  have hsec : ∀ S1 : Fin m1 → X, ENNReal.ofReal (1 - δ) ≤ ν (Prod.mk S1 ⁻¹' E) := by
    intro S1
    have h := srm_inverse_square_penalty_one_plus_eps_bound D c (g S1) (hA S1) m2 hm2 ε hε0 hε1
      (kcv S1) (hk1 S1) (hopt S1) δ hδ0
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact h
  have key := prod_measure_ge_of_sections (Measure.pi (fun _ : Fin m1 => D)) ν E _ hsec
  rw [measure_univ, mul_one] at key
  have hfin : μ E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc μ E ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 key
