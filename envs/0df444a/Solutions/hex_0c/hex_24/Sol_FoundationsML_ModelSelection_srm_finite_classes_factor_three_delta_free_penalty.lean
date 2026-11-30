-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_finite_classes_factor_three_delta_free_penalty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:32:55.776689+00:00
-- url     : https://prove2.me/submissions/a702ac83-ee32-42eb-8588-2be712bceff5

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_98.hex_25.Thm_FoundationsML_ModelSelection_srm_finite_classes_factor_three_oracle

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (N : ℕ → ℕ) (g : (k : ℕ) → Fin (N k) → X → Y)
    (hA : ∀ k j, MeasurableSet {x | g k j x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (ksel : (Fin m → X) → ℕ) (hsel : (Fin m → X) → X → Y) (hk1 : ∀ S, 1 ≤ ksel S)
    (hmem : ∀ S, ∃ j, hsel S = g (ksel S) j)
    (hopt : ∀ S k (j : Fin (N k)), 1 ≤ k →
      EmpiricalError S c (hsel S) +
          Real.log (Real.pi ^ 2 * (ksel S : ℝ) ^ 2 * N (ksel S) / 3) / m ≤
        EmpiricalError S c (g k j) + Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / 3) / m)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ k : ℕ, 1 ≤ k → ∀ j : Fin (N k), GeneralizationError D c (hsel S) ≤
          3 * GeneralizationError D c (g k j) +
            6 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / 3) / m +
            6 * Real.log (1 / δ) / m}).toReal := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the δ-dependent penalty is the δ-free one shifted by `log (1/δ)` whenever `N k > 0`
  have hsplit : ∀ k : ℕ, 1 ≤ k → 0 < N k →
      Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / (3 * δ)) =
        Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / 3) + Real.log (1 / δ) := by
    intro k hk hN
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hNr : (0 : ℝ) < N k := by exact_mod_cast hN
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hNpos : ∀ k (j : Fin (N k)), 0 < N k := fun k j => Nat.pos_of_ne_zero (fun h => by
    have := j.2; omega)
  have hopt' : ∀ S k (j : Fin (N k)), 1 ≤ k →
      EmpiricalError S c (hsel S) +
          Real.log (Real.pi ^ 2 * (ksel S : ℝ) ^ 2 * N (ksel S) / (3 * δ)) / m ≤
        EmpiricalError S c (g k j) + Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / (3 * δ)) / m := by
    intro S k j hk
    obtain ⟨j0, _⟩ := hmem S
    rw [hsplit (ksel S) (hk1 S) (hNpos _ j0), hsplit k hk (hNpos k j)]
    have := hopt S k j hk
    rw [add_div, add_div]
    linarith
  have key := srm_finite_classes_factor_three_oracle D c N g hA m hm δ hδ0 ksel hsel hk1 hmem hopt'
  refine key.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS
  simp only [Set.mem_setOf_eq] at hS ⊢
  intro k hk j
  have h := hS k hk j
  rw [hsplit k hk (hNpos k j)] at h
  have e : 6 * (Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / 3) + Real.log (1 / δ)) / m =
      6 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / 3) / m + 6 * Real.log (1 / δ) / m := by ring
  rw [e] at h
  linarith
