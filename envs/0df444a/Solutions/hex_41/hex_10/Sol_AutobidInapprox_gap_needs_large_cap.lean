-- Prove2me | solution 1 for AutobidInapprox.gap_needs_large_cap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:11:11.951433+00:00
-- url     : https://prove2.me/submissions/e0489baa-41a6-4714-a09b-580bde8c5e34

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_64.hex_41.Thm_AutobidInapprox_poa_two_minus_inv_cap

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ε : ℝ) (hε : 0 < ε)
    (hW : 0 < I.welfare x) (hgap : (2 - ε) * I.welfare x ≤ I.optAllocWelfare) :
    1 / ε ≤ I.M := by
  have hpoa := poa_two_minus_inv_cap I hv hNR m x heq
  have hM1 : 1 ≤ I.M := le_trans (heq.1 (Classical.arbitrary N)).1 (heq.1 (Classical.arbitrary N)).2
  have hM0 : 0 < I.M := by linarith
  -- M (2 - ε) W ≤ M OPT ≤ (2M - 1) W, so 1 ≤ ε M
  have h1 : I.M * ((2 - ε) * I.welfare x) ≤ (2 * I.M - 1) * I.welfare x :=
    le_trans (mul_le_mul_of_nonneg_left hgap hM0.le) hpoa
  have h2 : (1 - ε * I.M) * I.welfare x ≤ 0 := by nlinarith
  have h3 : 1 - ε * I.M ≤ 0 := by
    by_contra hcon; push Not at hcon
    have := mul_pos hcon hW; linarith
  rw [div_le_iff₀ hε]; linarith
