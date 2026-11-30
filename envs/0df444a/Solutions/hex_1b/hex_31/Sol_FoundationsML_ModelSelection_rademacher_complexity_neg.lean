-- Prove2me | solution 1 for FoundationsML.ModelSelection.rademacher_complexity_neg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:04:13.962344+00:00
-- url     : https://prove2.me/submissions/6252611d-8f7a-450e-8ffe-8f6aa5ece682

import Mathlib
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) (m : ℕ) (H : Set (X → ℝ)) :
    (∀ S : Fin m → X, EmpiricalRademacherComplexity ((fun h x => -h x) '' H) S =
      EmpiricalRademacherComplexity H S) ∧
    RademacherComplexity D ((fun h x => -h x) '' H) m = RademacherComplexity D H m := by
  have hE : ∀ S : Fin m → X, EmpiricalRademacherComplexity ((fun h x => -h x) '' H) S =
      EmpiricalRademacherComplexity H S := by
    intro S
    unfold EmpiricalRademacherComplexity
    congr 1
    have hinv : Function.Involutive (fun σ : Fin m → Bool => fun j => !σ j) := by
      intro σ; funext j; simp
    have hpt : ∀ σ : Fin m → Bool,
        sSup ((fun g : X → ℝ =>
          (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' H) =
        sSup ((fun g : X → ℝ =>
          (1 / (m : ℝ)) * ∑ i : Fin m, (if (hinv.toPerm _) σ i then (1 : ℝ) else -1) * g (S i)) ''
          ((fun h x => -h x) '' H)) := by
      intro σ
      rw [Set.image_image]
      congr 1
      apply Set.image_congr
      intro g _
      simp only [Function.Involutive.coe_toPerm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h]
    exact (Fintype.sum_equiv (hinv.toPerm _) _ _ hpt).symm
  refine ⟨hE, ?_⟩
  unfold RademacherComplexity
  simp_rw [hE]
