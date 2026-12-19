-- Prove2me | solution 1 for AutobidInapprox.signal_revenue_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:55:23.111294+00:00
-- url     : https://prove2.me/submissions/8afae97a-70a2-47ff-b589-8edd9d15dff9

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    (I : Instance N S) (γ : ℝ) (hsig : I.GammaSignals γ)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    γ * I.welfare x ≤ I.revenue m x ∧ I.revenue m x ≤ I.welfare x := by
  obtain ⟨-, hx, -, -, hros, -⟩ := heq
  refine ⟨?_, ?_⟩
  · unfold Instance.welfare Instance.revenue
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : γ * I.val i j ≤ I.price m i j := by
      unfold Instance.price Instance.effReserve
      exact (hsig i j).1.trans ((le_max_right _ _).trans (le_max_left _ _))
    nlinarith [(hx i j).1]
  · unfold Instance.revenue Instance.welfare
    exact Finset.sum_le_sum fun i _ => hros i
