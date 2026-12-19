-- Prove2me | solution 1 for AutobidInapprox.seq_objectives_rounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:32:25.762389+00:00
-- url     : https://prove2.me/submissions/e0415595-3082-443d-b753-1be52d7abc35

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hNR : I.NoReserve) (T : ℕ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    I.seqWelfare T x = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, I.welfare (x t) ∧
      I.seqRevenue T m x = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, I.revenue (m t) (x t) := by
  have hprice : ∀ (mm : N → ℝ) i j, I.price mm i j = I.highestOther mm i j := fun mm i j => by
    unfold Instance.price Instance.effReserve; rw [hNR.1 j, hNR.2 i j, max_self]
    exact max_eq_right ((Finset.le_fold_max 0).2 (Or.inl le_rfl))
  refine ⟨rfl, ?_⟩
  unfold Instance.seqRevenue Instance.revenue
  simp only [hprice]
