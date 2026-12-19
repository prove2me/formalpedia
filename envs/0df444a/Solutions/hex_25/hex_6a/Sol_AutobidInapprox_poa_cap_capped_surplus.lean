-- Prove2me | solution 1 for AutobidInapprox.poa_cap_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:14:28.578744+00:00
-- url     : https://prove2.me/submissions/ff4dba03-4b59-4707-8e0b-d14b3f57de7a

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_61.hex_e0.Thm_AutobidInapprox_welfare_loss_le_revenue_cap
import Theorems.hex_a3.hex_d3.Thm_AutobidInapprox_poa_capped_surplus

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.M * I.optAllocWelfare +
      (I.M - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * I.M - 1) * I.welfare x := by
  have h1 := welfare_loss_le_revenue_cap I hv hNR m x heq
  have h2 := (poa_capped_surplus I hv hNR m x heq).1
  have hrev : I.revenue m x = I.welfare x -
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by linarith
  rw [hrev] at h1
  linarith
