-- Prove2me | solution 1 for MultiwayGap2325.Main.approximationFactor_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T03:08:42.019459+00:00
-- url     : https://prove2.me/submissions/f35e6e1f-55d9-4744-a236-0829f04fd96a

import Definitions.hex_c5.hex_af.Def_MultiwayGap2325_Main_RandomCuts

open MeasureTheory Set
open MultiwayGap2325.Main
open scoped BigOperators ENNReal
universe u

theorem solution
    (q : ℕ) (hq : 2 ≤ q) (Ξ : Type u) [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P]
    (C : RandomNonOppositeCut q Ξ P) (α : ℝ) (hα : HasApproximationFactor C α) :
    1 ≤ α := by
  let i0 : Fin q := ⟨0, by omega⟩
  let i1 : Fin q := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h := hα (simplexVertex i0) (simplexVertex i1)
  have hset : {ξ | C.labeling (ξ, simplexVertex i0) ≠ C.labeling (ξ, simplexVertex i1)} = univ := by
    ext ξ
    simp only [mem_setOf_eq, mem_univ, iff_true]
    have h0 : C.labeling (ξ, simplexVertex i0) = some i0 := (C.nonOpposite ξ).1 i0
    have h1 : C.labeling (ξ, simplexVertex i1) = some i1 := (C.nonOpposite ξ).1 i1
    rw [h0, h1]
    simpa using hne
  have hd : simplexDistance (simplexVertex i0) (simplexVertex i1) = 1 := by
    unfold simplexDistance simplexVertex MultiwayCut.halfL1
    simp only
    have : ∀ l : Fin q, |(Pi.single i0 (1:ℝ) : Fin q → ℝ) l - (Pi.single i1 (1:ℝ) : Fin q → ℝ) l| =
        (Pi.single i0 (1:ℝ) : Fin q → ℝ) l + (Pi.single i1 (1:ℝ) : Fin q → ℝ) l := by
      intro l
      by_cases ha : l = i0
      · subst ha; simp [Pi.single_apply, hne]
      · by_cases hb : l = i1
        · subst hb; simp [Pi.single_apply, ha]
        · simp [Pi.single_apply, ha, hb]
    simp only [this, Finset.sum_add_distrib, Finset.sum_pi_single']
    simp; norm_num
  rw [hset, measure_univ, hd, mul_one] at h
  exact ENNReal.one_le_ofReal.mp h
