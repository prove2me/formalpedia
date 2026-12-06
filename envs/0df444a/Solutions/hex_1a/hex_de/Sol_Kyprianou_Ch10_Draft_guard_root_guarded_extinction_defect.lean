-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_root_guarded_extinction_defect
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T04:25:55.532959+00:00
-- url     : https://prove2.me/submissions/e0227211-c6f2-4716-8fe0-5100dc84f8a6

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters) (x : Kyprianou.Ch10.Time) (hx : 0 < x),
      ({q : Kyprianou.Ch10.Time | Kyprianou.Ch10.Mechanism.psi T q = 0} = ∅) →
      (Kyprianou.Ch10.StageD.extinctionProbability Y x =
          Kyprianou.Ch10.Immigration.expNegExtended
            ((Kyprianou.Ch10.Progeny.rightmostRoot
              (Kyprianou.Ch10.Mechanism.psi T)) * (x : Kyprianou.Ch10.Mass))) →
      (Kyprianou.Ch10.StageD.extinctionProbability Y x = 1 ∧
       Kyprianou.Ch10.Immigration.expNegExtended
            ((Kyprianou.Ch10.Progeny.rightmostRootGuarded
              (Kyprianou.Ch10.Mechanism.psi T)) * (x : Kyprianou.Ch10.Mass)) = 0) := by
  intro Ω inst Y T x hx hroots hpub
  classical
  have hset : ((fun q : Kyprianou.Ch10.Time =>
      (q : Kyprianou.Ch10.Mass)) '' {q : Kyprianou.Ch10.Time |
        Kyprianou.Ch10.Mechanism.psi T q = 0}) =
      (∅ : Set Kyprianou.Ch10.Mass) := by
    rw [hroots]
    simp
  have hs : sSup (∅ : Set Kyprianou.Ch10.Progeny.Mass) =
      (0 : Kyprianou.Ch10.Progeny.Mass) := by
    simp
  have hroot : Kyprianou.Ch10.Progeny.rightmostRoot
      (Kyprianou.Ch10.Mechanism.psi T) = (0 : Kyprianou.Ch10.Mass) := by
    rw [Kyprianou.Ch10.Progeny.rightmostRoot, hset, hs]
  have hguard : Kyprianou.Ch10.Progeny.rightmostRootGuarded
      (Kyprianou.Ch10.Mechanism.psi T) = (⊤ : Kyprianou.Ch10.Mass) := by
    have hne : ¬ Set.Nonempty {q : Kyprianou.Ch10.Time |
        Kyprianou.Ch10.Mechanism.psi T q = 0} := by
      intro hn
      rcases hn with ⟨q, hq⟩
      rw [hroots] at hq
      exact absurd hq (by simp)
    unfold Kyprianou.Ch10.Progeny.rightmostRootGuarded
    rw [dif_neg hne]
  have hxne : (x : Kyprianou.Ch10.Mass) ≠ (0 : Kyprianou.Ch10.Mass) :=
    ENNReal.coe_ne_zero.mpr (Ne.symm (ne_of_lt hx))
  have htop : (⊤ : Kyprianou.Ch10.Mass) * (x : Kyprianou.Ch10.Mass) =
      (⊤ : Kyprianou.Ch10.Mass) := ENNReal.top_mul hxne
  constructor
  · rw [hpub, hroot]
    simp [Kyprianou.Ch10.Immigration.expNegExtended]
  · rw [hguard, htop]
    simp [Kyprianou.Ch10.Immigration.expNegExtended]
