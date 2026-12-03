-- Prove2me | solution 1 for TailRiskTheory.Generator.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T01:13:38.106152+00:00
-- url     : https://prove2.me/submissions/4f08e46a-46e4-4e7c-8d4f-a5ea8efc0108

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
import Theorems.hex_4c.hex_55.Thm_TailRiskTheory_Generator_lemma_B1_i
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)
open TailRiskTheory.Generator

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho : (Ω → ℝ) → ℝ) (hrho : IsPTailRiskMeasure P p rho) :
    (∃ rhoStar : (Ω → ℝ) → ℝ, IsPTailPair P p rho rhoStar) ∧
    (∀ rhoStar : (Ω → ℝ) → ℝ, IsPTailPair P p rho rhoStar →
      ∀ X ∈ Linf P, ∀ Z ∈ Linf P, IsPMixOf P p X Z → rhoStar X = rho Z) := by
  classical
  let rhoStar : (Ω → ℝ) → ℝ := fun Z =>
    if h : ∃ X ∈ Linf P, IsPTailOf P p X Z then rho (Classical.choose h) else 0
  have lawinv : TailRiskSharing.VaRTail.IsLawInvariant P (Linf P) rhoStar := by
    intro Z hZ Y hY hsame
    by_cases hZe : ∃ X ∈ Linf P, IsPTailOf P p X Z
    · have hYe : ∃ X ∈ Linf P, IsPTailOf P p X Y := by
        let X := Classical.choose hZe
        refine ⟨X, (Classical.choose_spec hZe).1, ?_⟩
        intro x
        rw [← hsame x]
        exact (Classical.choose_spec hZe).2 x
      have hrhoeq : rho (Classical.choose hZe) = rho (Classical.choose hYe) := by
        apply hrho (Classical.choose hZe) (Classical.choose_spec hZe).1
          (Classical.choose hYe) (Classical.choose_spec hYe).1
        intro x
        rw [← (Classical.choose_spec hZe).2 x, hsame x, (Classical.choose_spec hYe).2 x]
      simp only [rhoStar]
      rw [dif_pos hZe, dif_pos hYe]
      exact hrhoeq
    · have hYne : ¬ ∃ X ∈ Linf P, IsPTailOf P p X Y := by
        intro hYe
        apply hZe
        let X := Classical.choose hYe
        refine ⟨X, (Classical.choose_spec hYe).1, ?_⟩
        intro x
        rw [hsame x]
        exact (Classical.choose_spec hYe).2 x
      simp only [rhoStar]
      rw [dif_neg hZe, dif_neg hYne]
  constructor
  · refine ⟨rhoStar, lawinv, ?_⟩
    intro X hX Z hZ htail
    have hZe : ∃ W ∈ Linf P, IsPTailOf P p W Z := ⟨X, hX, htail⟩
    have hrhoeq : rho X = rho (Classical.choose hZe) := by
      apply hrho X hX (Classical.choose hZe) (Classical.choose_spec hZe).1
      intro x
      rw [← htail x, (Classical.choose_spec hZe).2 x]
    change rho X = (if h : ∃ W ∈ Linf P, IsPTailOf P p W Z
      then rho (Classical.choose h) else 0)
    rw [dif_pos hZe]
    exact hrhoeq
  · intro rs hrs X hX Z hZ hmix
    have htail : IsPTailOf P p Z X :=
      TailRiskTheory.Generator.lemma_B1_i P hP p hp0 hp1 X Z hX hZ hmix
    exact (hrs.2 Z hZ X hX htail).symm
