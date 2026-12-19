-- Prove2me | solution 1 for AutobidInapprox.poa_value_ratio_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:29:43.397021+00:00
-- url     : https://prove2.me/submissions/3b780fae-1990-4c22-bb4f-38ca5ada73d0

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_95.hex_a7.Thm_AutobidInapprox_welfare_loss_le_revenue_value_ratio
import Theorems.hex_a3.hex_d3.Thm_AutobidInapprox_poa_capped_surplus

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare + (ρ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * ρ - 1) * I.welfare x := by
  have h1 := welfare_loss_le_revenue_value_ratio I hv hNR m x heq ρ hρ1 hρ
  have h2 := (poa_capped_surplus I hv hNR m x heq).1
  have hrev : I.revenue m x = I.welfare x - ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by linarith
  rw [hrev] at h1
  linarith
