-- Prove2me | solution 1 for AutobidInapprox.near_worst_equilibrium_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:09:20.55248+00:00
-- url     : https://prove2.me/submissions/c93959e4-bc91-4bca-988d-23e1f17578e8

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_e5.hex_57.Thm_AutobidInapprox_welfare_loss_le_overbidders_welfare
import Theorems.hex_a3.hex_d3.Thm_AutobidInapprox_poa_capped_surplus
import Theorems.hex_71.hex_98.Thm_AutobidInapprox_welfare_loss_le_revenue

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ε : ℝ)
    (hnear : (2 - ε) * I.welfare x ≤ I.optAllocWelfare) :
    (1 - ε) * I.welfare x ≤ ∑ i, (if 1 < m i then ∑ j, x i j * I.val i j else 0) ∧
    ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      ε * I.welfare x ∧
    (1 - ε) * I.welfare x ≤ I.revenue m x := by
  have h1 := welfare_loss_le_overbidders_welfare I hv hNR m x heq
  have h2 := (poa_capped_surplus I hv hNR m x heq).2
  have h3 := (welfare_loss_le_revenue I hv hNR m x heq).1
  refine ⟨by linarith, by linarith, by linarith⟩
