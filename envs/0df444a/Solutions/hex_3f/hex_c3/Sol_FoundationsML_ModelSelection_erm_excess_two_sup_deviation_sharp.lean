-- Prove2me | solution 1 for FoundationsML.ModelSelection.erm_excess_two_sup_deviation_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:34:25.581302+00:00
-- url     : https://prove2.me/submissions/9f53ac95-e454-42b7-9d3a-5e7bd7ebe522

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory FoundationsML.ModelSelection

theorem solution :
    ∃ (D : Measure Bool) (_ : IsProbabilityMeasure D) (c : Bool → Bool) (H : Set (Bool → Bool))
      (S : Fin 2 → Bool) (hS : Bool → Bool),
      hS ∈ H ∧ (∀ h ∈ H, EmpiricalError S c hS ≤ EmpiricalError S c h) ∧
      0 < GeneralizationError D c hS - sInf (GeneralizationError D c '' H) ∧
      GeneralizationError D c hS - sInf (GeneralizationError D c '' H) =
        2 * ⨆ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| := by
  set D : Measure Bool := Measure.dirac true with hD
  set c : Bool → Bool := fun _ => true with hc
  set S : Fin 2 → Bool := ![true, false] with hS
  have hR1 : GeneralizationError D c id = 0 := by
    unfold GeneralizationError
    have : {x : Bool | id x ≠ c x} = {false} := by ext x; cases x <;> simp [c]
    rw [this, hD, Measure.dirac_apply' _ (MeasurableSet.singleton _)]; simp
  have hR2 : GeneralizationError D c (fun b => !b) = 1 := by
    unfold GeneralizationError
    have : {x : Bool | (fun b => !b) x ≠ c x} = {true} := by ext x; cases x <;> simp [c]
    rw [this, hD, Measure.dirac_apply' _ (MeasurableSet.singleton _)]; simp
  have key : ∀ (s : Finset (Fin 2)) (a : Fin 2), s = {a} → ((s.card : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by
    intro s a hs; rw [hs]; simp
  have hE1 : EmpiricalError S c id = 1 / 2 := by
    unfold EmpiricalError
    apply key _ 1
    ext i; fin_cases i <;> simp [S, c]
  have hE2 : EmpiricalError S c (fun b => !b) = 1 / 2 := by
    unfold EmpiricalError
    apply key _ 0
    ext i; fin_cases i <;> simp [S, c]
  have hInf : sInf (GeneralizationError D c '' {id, fun b => !b}) = 0 := by
    rw [Set.image_pair, hR1, hR2, csInf_pair]; norm_num
  have hsup : (⨆ h ∈ ({id, fun b => !b} : Set (Bool → Bool)),
      |GeneralizationError D c h - EmpiricalError S c h|) = 1 / 2 := by
    have hval : ∀ h ∈ ({id, fun b => !b} : Set (Bool → Bool)),
        |GeneralizationError D c h - EmpiricalError S c h| = 1 / 2 := by
      intro h hh
      rcases hh with rfl | rfl
      · rw [hR1, hE1]; norm_num
      · rw [hR2, hE2]; norm_num
    have hinner : ∀ h, (⨆ (_ : h ∈ ({id, fun b => !b} : Set (Bool → Bool))),
        |GeneralizationError D c h - EmpiricalError S c h|) ≤ 1 / 2 := by
      intro h
      by_cases hh : h ∈ ({id, fun b => !b} : Set (Bool → Bool))
      · rw [ciSup_pos hh, hval h hh]
      · rw [ciSup_neg hh, Real.sSup_empty]; norm_num
    apply le_antisymm (ciSup_le hinner)
    have hmem : (id : Bool → Bool) ∈ ({id, fun b => !b} : Set (Bool → Bool)) := by simp
    have hbdd : BddAbove (Set.range fun h => ⨆ (_ : h ∈ ({id, fun b => !b} : Set (Bool → Bool))),
        |GeneralizationError D c h - EmpiricalError S c h|) := ⟨1 / 2, by
      rintro _ ⟨h, rfl⟩; exact hinner h⟩
    calc (1 / 2 : ℝ) = ⨆ (_ : (id : Bool → Bool) ∈ ({id, fun b => !b} : Set (Bool → Bool))),
          |GeneralizationError D c id - EmpiricalError S c id| := by
          rw [ciSup_pos hmem, hval id hmem]
      _ ≤ _ := le_ciSup hbdd id
  refine ⟨D, inferInstance, c, {id, fun b => !b}, S, fun b => !b, by simp, ?_, ?_, ?_⟩
  · intro h hh
    rcases hh with rfl | hh
    · rw [hE1, hE2]
    · simp only [Set.mem_singleton_iff] at hh; rw [hh]
  · rw [hInf, hR2]; norm_num
  · rw [hInf, hR2, hsup]; norm_num
