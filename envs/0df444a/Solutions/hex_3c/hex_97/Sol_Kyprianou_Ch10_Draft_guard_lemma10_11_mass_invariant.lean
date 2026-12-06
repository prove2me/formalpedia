-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_lemma10_11_mass_invariant
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T05:56:45.612487+00:00
-- url     : https://prove2.me/submissions/0e3dce50-432c-412a-99c7-a659bef9deac

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (x : Kyprianou.Ch10.Time),
        0 < x →
        ∀ (C : Kyprianou.Ch10.Conditioning.CandidateLaw Ω),
          (∀ (t : Kyprianou.Ch10.Time) (A : Set Ω),
            0 < t → @MeasurableSet Ω (C.filtration t) A →
              C.tilted A =
                ∫⁻ ω in A, Kyprianou.Ch10.StageDConditioning.levyDensity X x t ω ∂ X.law (x : ℝ)) →
          ∀ (t₁ t₂ : Kyprianou.Ch10.Time),
            0 < t₁ → 0 < t₂ →
            (∫⁻ ω in Set.univ, Kyprianou.Ch10.StageDConditioning.levyDensity X x t₁ ω ∂ X.law (x : ℝ)) =
            (∫⁻ ω in Set.univ, Kyprianou.Ch10.StageDConditioning.levyDensity X x t₂ ω ∂ X.law (x : ℝ)) := by
  intro Ω m X x hx C htilt t₁ t₂ h₁ h₂
  have e₁ := htilt t₁ Set.univ h₁ MeasurableSet.univ
  have e₂ := htilt t₂ Set.univ h₂ MeasurableSet.univ
  exact e₁.symm.trans e₂
