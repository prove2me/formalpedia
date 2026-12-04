-- Prove2me | solution 1 for PriceIgnorance.Pairwise.fact_2_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:59:14.013875+00:00
-- url     : https://prove2.me/submissions/0ad92e16-b04f-45bb-ad9a-a3afcd6efd6c

import Mathlib
import Definitions.hex_1e.hex_68.Def_LaconicBarrier_KWiseIndep
import Definitions.hex_5c.hex_d1.Def_PriceIgnorance_Pairwise_Instance

open MeasureTheory ProbabilityTheory

open PriceIgnorance.Pairwise in
theorem solution {n m : ℕ} (k : ℕ) (Dv : Fin m → Measure (Fin n → ℝ))
    (hprob : ∀ j, IsProbabilityMeasure (Dv j))
    (hmarg : ∀ j j' i, (Dv j).map (coord i) = (Dv j').map (coord i))
    (hk : ∀ j, LaconicBarrier.KWiseIndep (Dv j) coord k)
    (lam : Fin m → ℝ) (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∑ j, lam j = 1) :
    LaconicBarrier.KWiseIndep (∑ j, ENNReal.ofReal (lam j) • Dv j) coord k := by
  have hm : Nonempty (Fin m) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hlam1
  obtain ⟨j0⟩ := hm
  have hsum : ∑ j, ENNReal.ofReal (lam j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hlam0 j), hlam1, ENNReal.ofReal_one]
  have hcm : ∀ i : Fin n, Measurable (coord i : (Fin n → ℝ) → ℝ) := fun i => measurable_pi_apply i
  have marg : ∀ j (i : Fin n) (A : Set ℝ), MeasurableSet A →
      Dv j (coord i ⁻¹' A) = Dv j0 (coord i ⁻¹' A) := by
    intro j i A hA
    rw [← Measure.map_apply (hcm i) hA, ← Measure.map_apply (hcm i) hA, hmarg j j0 i]
  intro S hS
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  have key : ∀ j, Dv j (⋂ i ∈ T, (fun i : S => coord (i : Fin n)) i ⁻¹' sets i) =
      ∏ i ∈ T, Dv j ((fun i : S => coord (i : Fin n)) i ⁻¹' sets i) := by
    intro j
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hk j S hS)) T hsets
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul] at key ⊢
  simp only [key]
  have h1 : ∀ j, ∏ i ∈ T, Dv j (coord (i : Fin n) ⁻¹' sets i) =
      ∏ i ∈ T, Dv j0 (coord (i : Fin n) ⁻¹' sets i) := by
    intro j
    exact Finset.prod_congr rfl (fun i hi => marg j i _ (hsets i hi))
  have h2 : ∀ i ∈ T, ∑ j, ENNReal.ofReal (lam j) * Dv j (coord (i : Fin n) ⁻¹' sets i) =
      Dv j0 (coord (i : Fin n) ⁻¹' sets i) := by
    intro i hi
    simp only [marg _ i _ (hsets i hi)]
    rw [← Finset.sum_mul, hsum, one_mul]
  simp only [h1]
  rw [← Finset.sum_mul, hsum, one_mul, Finset.prod_congr rfl h2]
