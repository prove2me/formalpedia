-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_lemma10_11_published_implies_marginal
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T05:58:41.846518+00:00
-- url     : https://prove2.me/submissions/2cf6bb80-214c-4124-85e7-6ad4e89f6b42

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.Levy.HasLevyLaw X →
        Kyprianou.Ch10.HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Kyprianou.Ch10.Mass)) T →
        T.killing = 0 →
        (∃ slope : EReal, Kyprianou.Ch10.HasRightSlope (Kyprianou.Ch10.Mechanism.psi T) slope ∧ 0 ≤ slope) →
        Kyprianou.Ch10.StageDConditioning.lemma10_11_source_type X T →
        ∀ (x : Kyprianou.Ch10.Time), 0 < x →
          ∀ (C : Kyprianou.Ch10.Conditioning.CandidateLaw Ω),
            C.original = X.law (x : ℝ) →
            (∀ (t : Kyprianou.Ch10.Time) (A : Set Ω),
              0 < t → @MeasurableSet Ω (C.filtration t) A →
                C.tilted A =
                  ∫⁻ ω in A, Kyprianou.Ch10.StageDConditioning.levyDensity X x t ω ∂ X.law (x : ℝ)) →
            ((∀ (t : Kyprianou.Ch10.Time), 0 < t →
                ((∫⁻ ω in Set.univ, Kyprianou.Ch10.StageDConditioning.levyDensity X x t ω ∂ X.law (x : ℝ)) = 1 ↔
                  Kyprianou.Ch10.CriticalMechanism (Kyprianou.Ch10.Mechanism.psi T))) ∧
             (Kyprianou.Ch10.SubcriticalMechanism (Kyprianou.Ch10.Mechanism.psi T) →
                ∀ (t : Kyprianou.Ch10.Time), 0 < t →
                  (∫⁻ ω in Set.univ, Kyprianou.Ch10.StageDConditioning.levyDensity X x t ω ∂ X.law (x : ℝ)) < 1)) := by
  intro Ω m X T hLaw hExp hKill hSlope hPub x hx C hC hDens
  have hpub := hPub hLaw hExp hKill hSlope x hx C hC hDens
  constructor
  · intro t ht
    have e := hDens t Set.univ ht MeasurableSet.univ
    constructor
    · intro hEq
      apply hpub.1.mp
      rw [e]
      exact hEq
    · intro hCrit
      rw [← e]
      exact hpub.1.mpr hCrit
  · intro hSub t ht
    have e := hDens t Set.univ ht MeasurableSet.univ
    have hlt := hpub.2 hSub
    rw [e] at hlt
    exact hlt
