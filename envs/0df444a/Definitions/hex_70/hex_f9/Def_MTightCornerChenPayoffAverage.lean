-- Prove2me | Definitions.hex_70.hex_f9.Def_MTightCornerChenPayoffAverage
-- name    : MTightCornerChenPayoffAverage
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:34:14.796607+00:00
-- url     : https://prove2.me/theorems/70f92537-a341-586d-be46-6cf932a08cae
-- title:
--   Matroid prophet module Submission.TightCorner.ChenPayoffAverage
-- statement:
--   Module `Submission.TightCorner.ChenPayoffAverage` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenPayoffAverage.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_67.hex_9f.Def_MTightCornerParameters
import Definitions.hex_ba.hex_23.Def_MOAIProbabilityMatroidProphetWeightedPayoff
import Mathlib.Tactic.LinearCombination

/-! The trimmed candidate mass pays all three loss terms. Since the
resulting coefficient is positive, only a lower bound on candidate mass
is needed. -/

namespace TightCorner
open OAI.MatroidProphet

theorem chen_main_payoff_average {α : Type*} [DecidableEq α] (V : Finset α)
    (massY massU payoff : Finset α → ℝ) (W m : ℝ)
    (hY : (1-33/4000) * bitsExpectation (fun _ => (h : ℝ)) V massU ≤
      bitsExpectation (fun _ => (h : ℝ)) V massY)
    (hU : (1 - (h : ℝ)) * W ≤ bitsExpectation (fun _ => (h : ℝ)) V massU)
    (hpay : ∀ H ⊆ V,
      (boost : ℝ) / (K : ℝ) *
        ((((B : ℝ) - 1) / B) * ((gamma : ℝ) * massY H - (loss B : ℝ) * massU H) -
          ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) * m) ≤ payoff H) :
    (((B : ℝ) - 1) / B) * (boost : ℝ) * (slack B : ℝ) / (K : ℝ) * W -
      (boost : ℝ) * ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) / (K : ℝ) * m ≤
      bitsExpectation (fun _ => (h : ℝ)) V payoff := by
  let β := ((B : ℝ) - 1) / B
  let τ := (boost : ℝ) / (K : ℝ)
  let q : α → ℝ := fun _ => (h : ℝ)
  let E := fun f => bitsExpectation q V f
  have hB : 1 < (B : ℝ) := by exact_mod_cast ((by norm_num : (1 : ℚ) < 139).trans base_gt)
  have hβ : 0 ≤ β := div_nonneg (sub_pos.mpr hB).le (zero_lt_one.trans hB).le
  have hτ : 0 ≤ τ := by dsimp [τ]; norm_num [boost, K, kappa, nu]
  have hγ : 0 ≤ (gamma : ℝ) := by exact_mod_cast gamma_pos.le
  have hs : (slack B : ℝ) = (1 - (h : ℝ)) * ((gamma : ℝ) * (1-33/4000) - (loss B : ℝ)) := by
    unfold slack; push_cast; rfl
  have hp : 0 ≤ (gamma : ℝ) * (1-33/4000) - (loss B : ℝ) := by
    have hh : 0 < (slack B : ℝ) := by exact_mod_cast slack_B_pos
    rw [hs] at hh
    exact (pos_of_mul_pos_right hh (by norm_num [h])).le
  have he := bitsExpectation_mono q (fun _ => by norm_num [q, h])
    (fun _ => by norm_num [q, h]) V hpay
  change E (fun H => τ * (β * ((gamma : ℝ) * massY H - (loss B : ℝ) * massU H) -
    ((gamma : ℝ) * kappa + a0) * m)) ≤ E payoff at he
  dsimp only [E] at he
  simp only [bitsExpectation_mul_const, bitsExpectation_sub, bitsExpectation_const] at he
  rw [hs]
  change β * (boost : ℝ) * _ / (K : ℝ) * W - (boost : ℝ) * _ / (K : ℝ) * m ≤ E payoff
  have hu := mul_le_mul_of_nonneg_left hU hp
  have hy := mul_le_mul_of_nonneg_left hY hγ
  unfold q at he
  simp only [τ, div_eq_mul_inv] at he hu hy ⊢
  linear_combination he + τ * β * hu + τ * β * hy

end TightCorner


