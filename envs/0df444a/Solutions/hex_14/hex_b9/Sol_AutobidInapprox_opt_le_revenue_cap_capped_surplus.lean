-- Prove2me | solution 1 for AutobidInapprox.opt_le_revenue_cap_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:43:04.939174+00:00
-- url     : https://prove2.me/submissions/feed41b8-92cd-412e-b0b9-6833eb45029d

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_25.hex_6a.Thm_AutobidInapprox_poa_cap_capped_surplus
import Theorems.hex_a3.hex_d3.Thm_AutobidInapprox_poa_capped_surplus

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.revenue m x + I.M * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  have h1 := poa_cap_capped_surplus I hv hNR m x heq
  have h2 := (poa_capped_surplus I hv hNR m x heq).1
  have hW : I.welfare x = I.revenue m x + ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by linarith
  rw [hW] at h1
  linarith
