-- Prove2me | solution 1 for AutobidInapprox.poa_cap_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:53:34.710028+00:00
-- url     : https://prove2.me/submissions/6d6933e3-7c48-4b51-b8e4-9f84e2c221c0

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_9a.hex_2b.Thm_AutobidInapprox_poa_spread_reserves

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.M * (I.optAllocWelfare - I.welfare x) ≤ (I.M - 1) * I.revenue m x ∧
      I.M * I.optAllocWelfare ≤ (2 * I.M - 1) * I.welfare x := by
  obtain i0 := Classical.arbitrary N
  have hM1 : 1 ≤ I.M := le_trans (heq.1 i0).1 (heq.1 i0).2
  refine poa_spread_reserves I hv m x heq hfull I.M hM1 fun i i' => ?_
  have h1 := (heq.1 i).2
  have h2 := (heq.1 i').1
  nlinarith
