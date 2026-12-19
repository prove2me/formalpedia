-- Prove2me | solution 1 for AutobidInapprox.signal_gap_needs_cap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:13:43.708436+00:00
-- url     : https://prove2.me/submissions/00fbf866-12e3-4602-9cea-7f32a910c587

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
import Theorems.hex_1d.hex_f8.Thm_AutobidInapprox_signal_poa_cap

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (hW : 0 < I.welfare x)
    (hgap : 2 * I.welfare x ≤ (1 + γ) * I.optAllocWelfare) :
    1 ≤ γ * I.M := by
  have hpoa := signal_poa_cap I hv γ hγ0 hγ1.le hsig m x heq hfull
  have hM1 : 1 ≤ I.M := le_trans (heq.1 (Classical.arbitrary N)).1 (heq.1 (Classical.arbitrary N)).2
  have hMg : 0 ≤ I.M - γ := by linarith
  -- 2 (M - γ) W ≤ (1 + γ)(M - γ) OPT ≤ (1 + γ)(2M - 1 - γM) W
  have h1 : (I.M - γ) * (2 * I.welfare x) ≤ (1 + γ) * ((2 * I.M - 1 - γ * I.M) * I.welfare x) := by
    have a := mul_le_mul_of_nonneg_left hgap hMg
    have b := mul_le_mul_of_nonneg_left hpoa (show (0:ℝ) ≤ 1 + γ by linarith)
    nlinarith
  -- the difference is (1 - γ)(γM - 1) W ≥ 0
  have h2 : 0 ≤ (1 - γ) * (γ * I.M - 1) * I.welfare x := by nlinarith
  have h3 : 0 ≤ (1 - γ) * (γ * I.M - 1) := by
    by_contra hcon; push Not at hcon
    have := mul_neg_of_neg_of_pos hcon hW; linarith
  have h4 : 0 ≤ γ * I.M - 1 := by
    by_contra hcon; push Not at hcon
    have := mul_neg_of_pos_of_neg (show (0:ℝ) < 1 - γ by linarith) hcon; linarith
  linarith
