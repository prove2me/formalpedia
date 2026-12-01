-- Prove2me | solution 2 for Kyprianou.Ch03.germ_zero_one_le_nullCompletion
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:32:28.169629+00:00
-- url     : https://prove2.me/submissions/7cbe06b1-626b-448f-b1fc-054affc09272

import Mathlib
import Definitions.hex_e2.hex_59.Def_DurrettProbability_Brownian
open MeasureTheory ProbabilityTheory DurrettProbability Set
open scoped NNReal
set_option autoImplicit false

theorem solution : ¬ (∀ {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (h01 : ∀ {A : Set Omega}, @MeasurableSet Omega (germSigma Y) A → P A = 0 ∨ P A = 1),
    germSigma Y ≤
      MeasurableSpace.generateFrom
        {A : Set Omega | ∃ N : Set Omega, MeasurableSet N ∧ P N = 0 ∧ A ⊆ N}) := by
  intro h
  letI : MeasurableSpace Bool := ⊥
  let Y : NNReal → Bool → Real := fun _ ω => if ω then 1 else 0
  let P : Measure Bool := Measure.dirac true
  -- every nonempty set has outer measure one
  have hP : ∀ S : Set Bool, S.Nonempty → P S = 1 := by
    intro S hS
    apply le_antisymm prob_le_one
    rw [← measure_toMeasurable S]
    rcases MeasurableSpace.measurableSet_bot_iff.mp (measurableSet_toMeasurable P S) with h' | h'
    · exact absurd (h' ▸ subset_toMeasurable P S) (fun hsub => by
        obtain ⟨x, hx⟩ := hS; exact hsub hx)
    · rw [h', measure_univ]
  have h01 : ∀ {A : Set Bool}, @MeasurableSet Bool (germSigma Y) A → P A = 0 ∨ P A = 1 := by
    intro A _
    rcases A.eq_empty_or_nonempty with h' | h'
    · left; rw [h', measure_empty]
    · right; exact hP A h'
  have hA : @MeasurableSet Bool (germSigma Y) {true} := by
    unfold germSigma
    rw [MeasurableSpace.measurableSet_iInf]
    intro t
    rw [MeasurableSpace.measurableSet_iInf]
    intro _
    unfold pastSigma
    have h0 : (0 : NNReal) ∈ Set.Iic t := Set.mem_Iic.mpr (zero_le (a := t))
    refine (le_iSup₂ (f := fun s (_ : s ∈ Set.Iic t) =>
      MeasurableSpace.comap (Y s) (inferInstance : MeasurableSpace ℝ)) 0 h0) _ ?_
    refine ⟨{1}, measurableSet_singleton 1, ?_⟩
    ext ω; cases ω <;> simp [Y]
  have hle := h P Y h01 _ hA
  -- the generating family only contains the empty set
  have hgen : MeasurableSpace.generateFrom
      {A : Set Bool | ∃ N : Set Bool, MeasurableSet N ∧ P N = 0 ∧ A ⊆ N} = ⊥ := by
    apply le_antisymm _ bot_le
    apply MeasurableSpace.generateFrom_le
    rintro A ⟨N, hN, hPN, hAN⟩
    rcases N.eq_empty_or_nonempty with h' | h'
    · rw [h', Set.subset_empty_iff] at hAN; rw [hAN]; exact MeasurableSet.empty
    · rw [hP N h'] at hPN; exact absurd hPN one_ne_zero
  rw [hgen] at hle
  rcases MeasurableSpace.measurableSet_bot_iff.mp hle with h' | h'
  · exact absurd (h' ▸ Set.mem_singleton true : true ∈ (∅ : Set Bool)) (Set.notMem_empty _)
  · have : false ∈ ({true} : Set Bool) := h' ▸ Set.mem_univ false
    simp at this
