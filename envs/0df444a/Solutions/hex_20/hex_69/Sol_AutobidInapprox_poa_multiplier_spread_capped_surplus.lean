-- Prove2me | solution 1 for AutobidInapprox.poa_multiplier_spread_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:29:43.301698+00:00
-- url     : https://prove2.me/submissions/4e55b6c1-8319-4586-92db-56bace955319

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_3c.hex_1e.Thm_AutobidInapprox_welfare_loss_le_revenue_spread
import Theorems.hex_a3.hex_d3.Thm_AutobidInapprox_poa_capped_surplus

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * I.optAllocWelfare + (κ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * κ - 1) * I.welfare x := by
  have h1 := welfare_loss_le_revenue_spread I hv hNR m x heq κ hκ
  have h2 := (poa_capped_surplus I hv hNR m x heq).1
  have hrev : I.revenue m x = I.welfare x - ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by linarith
  rw [hrev] at h1
  linarith
