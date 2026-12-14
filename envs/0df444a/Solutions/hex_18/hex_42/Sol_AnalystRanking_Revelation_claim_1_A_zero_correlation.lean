-- Prove2me | solution 1 for AnalystRanking.Revelation.claim_1_A_zero_correlation
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:21.466101+00:00
-- url     : https://prove2.me/submissions/5afa7094-35e2-4fdf-a940-17c525749ddf

import Mathlib
import Definitions.hex_bf.hex_2f.Def_AnalystRanking_Revelation_dUh
import Definitions.hex_b9.hex_2f.Def_AnalystRanking_Revelation_dUl

open AnalystRanking.Revelation

theorem solution (γ ρ q w1 w0 w2 : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hw20 : w2 < w0) (hw01 : w0 < w1) (hρ : ρ = 0) :
    (1 - γ ≤ q → 0 ≤ dUh w1 w0 w2 q γ ρ (1, 1)) ∧ (q ≤ γ → 0 ≤ dUl w1 w0 w2 q γ ρ (1, 1)) := by
  subst ρ
  have hγ0 : 0 < γ := lt_trans (by norm_num) hγ1
  have hMarg (s : Bool) : 0 < sigProbMarg q γ s := by
    cases s <;> simp [sigProbMarg, prior, sigMarg] <;> positivity
  -- In either state, this is the gain from being correct instead of incorrect.
  let gain := γ * (w0 - w2) + (1 - γ) * (w1 - w0)
  have hGain : 0 < gain :=
    add_pos (mul_pos hγ0 (sub_pos.mpr hw20)) (mul_pos (sub_pos.mpr hγ2) (sub_pos.mpr hw01))
  constructor <;> intro h
  all_goals
    simp only [dUh, dUl, interimPay, ← sub_div]
    apply div_nonneg _ (hMarg _).le
    refine (mul_nonneg (sub_nonneg.mpr h) hGain.le).trans_eq ?_
    simp [prior, sigProb, sigMarg, fprob, rankPay, gain]
    ring
