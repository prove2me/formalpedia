-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.theorem10_1_conclusion_positive
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T04:29:11.545812+00:00
-- url     : https://prove2.me/submissions/a0f41f1e-28c8-4869-a718-69ee57407f47

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      Kyprianou.Ch10.HasBranching Y →
      Kyprianou.Ch10.HasPathMarkov Y →
      Kyprianou.Ch10.HasCadlagPaths Y →
      (∃ (u : ℝ → Kyprianou.Ch10.Time → ℝ)
          (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.Mechanism.HasCumulantODE u T ∧
          ∀ (x t theta : Kyprianou.Ch10.Time),
            Kyprianou.Ch10.laplace Y x t theta =
              Kyprianou.Ch10.expNegMass
                (Real.toNNReal (u (t : ℝ) theta)) (x : Kyprianou.Ch10.Mass)) →
      ∀ (x : Kyprianou.Ch10.Time) (t : Kyprianou.Ch10.Time)
        (theta : Kyprianou.Ch10.Time),
        0 < x → 0 < theta →
        0 < Kyprianou.Ch10.laplace Y x t theta := by
  intro Ω inst Y hB hM hC hex x t theta hx htheta
  classical
  rcases hex with ⟨u, T, hode, hl⟩
  rw [hl x t theta]
  have hne : (x : Kyprianou.Ch10.Mass) ≠ (⊤ : Kyprianou.Ch10.Mass) :=
    ENNReal.coe_ne_top
  unfold Kyprianou.Ch10.expNegMass
  rw [if_neg hne]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
