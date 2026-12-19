-- Prove2me | solution 1 for AutobidInapprox.seq_min_le_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:31:22.904785+00:00
-- url     : https://prove2.me/submissions/a5c50db4-b99b-42ec-9d99-677b9ee1012a

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq
import Theorems.hex_ea.hex_9e.Thm_AutobidInapprox_seq_optima_attained

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (β : ℝ) (hβ : 0 ≤ β)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    sInf {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x} ≤ I.revenue m x ∧
      sInf {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x} ≤ I.welfare x := by
  obtain ⟨hs, hr, hw⟩ := equilibrium_constant_seq I hNR m x heq T hT β hβ
  obtain ⟨_, ⟨m2, x2, _, hmin2⟩, _, ⟨m4, x4, _, hmin4⟩⟩ := seq_optima_attained I hV hNR T hT β hβ
  constructor
  · exact csInf_le ⟨_, by rintro _ ⟨m', x', h', rfl⟩; exact hmin2 m' x' h'⟩ ⟨_, _, hs, hr.symm⟩
  · exact csInf_le ⟨_, by rintro _ ⟨m', x', h', rfl⟩; exact hmin4 m' x' h'⟩ ⟨_, _, hs, hw.symm⟩
