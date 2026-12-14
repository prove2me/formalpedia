-- Prove2me | solution 1 for CommittedLiquidity.BreakEven.eq_23
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:36.194869+00:00
-- url     : https://prove2.me/submissions/0e570673-87b1-496a-ae09-661da4eab0ea

import Mathlib
import Definitions.hex_24.hex_57.Def_CommittedLiquidity_BreakEven_Model

open CommittedLiquidity.BreakEven

private lemma price_bounds (p : Params) (hp : p.Standing) (P : ℝ)
    (hP : P ∈ Set.Icc p.Plow (p.q * p.D2)) :
    p.θG < p.θstar P ∧ p.θG < p.θbar := by
  rcases hp with ⟨hw, hr, hq, hb, hbg, _, _, hs, hf, hq', hbar⟩
  have hg := hb.trans hbg
  have hg2 : p.θG < p.D2 := hs .G
  have hd2 := hg.trans hg2
  have hqpos : 0 < p.q := lt_trans (by positivity) hq'
  have hrpos : 0 < p.rD := by linarith only [hr]
  have hd1 : 0 < p.D1 := by
    unfold Params.D1
    positivity
  have hx : 0 < p.D2 - p.F := by
    unfold Params.D2
    rw [add_sub_cancel_right]
    exact mul_pos hw hrpos
  have hD : (p.D2 - p.F) * p.q = p.D1 := by
    unfold Params.D2 Params.D1
    ring
  have hd1low : p.D1 < p.Plow := by
    have h := mul_lt_of_lt_one_right hx hq
    rw [hD] at h
    unfold Params.Plow
    linarith only [hb, hf, h]
  constructor
  · have h1P := hd1low.trans_le hP.1
    have hPpos := hd1.trans h1P
    have hden : 0 < 1 - p.q * p.D1 / P :=
      sub_pos.mpr ((div_lt_one hPpos).mpr ((mul_lt_of_lt_one_left hd1 hq).trans h1P))
    apply hg2.trans_le
    unfold Params.θstar
    apply (le_div_iff₀ hden).mpr
    rw [mul_sub, mul_one, sub_le_sub_iff_left, ← mul_div_assoc]
    apply (le_div_iff₀ hPpos).mpr
    calc
      p.D1 * P ≤ p.D1 * (p.q * p.D2) := mul_le_mul_of_nonneg_left hP.2 hd1.le
      _ = _ := by ring
  · have hlow : p.Plow < p.q * p.D2 := by
      have h := (div_lt_iff₀ (by positivity : 0 < 2 * p.D2)).mp
        (show p.θG / (2 * p.D2) < p.q - 1 / 2 by linarith only [hq'])
      unfold Params.Plow
      linarith only [hbg, h]
    have hlpos := hd1.trans hd1low
    have hden : 0 < 1 - p.D1 / p.Plow :=
      sub_pos.mpr ((div_lt_one hlpos).mpr hd1low)
    apply hg2.trans
    refine lt_trans ?_ hbar
    apply (lt_div_iff₀ hden).mpr
    rw [mul_sub, mul_one, sub_lt_comm, ← mul_div_assoc]
    apply (lt_div_iff₀ hlpos).mpr
    calc
      (p.D2 - p.F) * p.Plow < (p.D2 - p.F) * (p.q * p.D2) :=
        mul_lt_mul_of_pos_left hlow hx
      _ = p.D2 * p.D1 := by rw [← mul_assoc, hD, mul_comm]

private lemma run_weight (r t l b : ℝ) (hl : 0 < b - l) (M : ℕ) (hM : M ≤ 2) :
    r * ((t - l) / (b - l)) ^ M * (1 - (t - l) / (b - l)) ^ (2 - M) =
      r * (b - t) ^ (2 - M) / (b - l) ^ 2 * (t - l) ^ M := by
  have htail : 1 - (t - l) / (b - l) = (b - t) / (b - l) := by
    field_simp
    ring
  rw [htail, div_pow, div_pow, ← mul_div_assoc r, div_mul_div_comm, ← pow_add,
    Nat.add_sub_of_le hM]
  ring

private lemma posterior_average (w a b c d e x y : ℝ) (h : 0 < a + b) :
    w * a * c * d * e * x + w * b * c * d * e * y =
      (w * a + w * b) * c * d * e * (a / (a + b) * x + b / (a + b) * y) := by
  field_simp

private lemma both_states (f : State → ℝ) : (∑ s, f s) = f .B + f .G := by
  change (∑ s ∈ ({State.G, State.B} : Finset State), f s) = _
  rw [Finset.sum_pair (by decide), add_comm]

theorem solution (p : Params) (hp : p.Standing) (P : ℝ)
    (hP : P ∈ Set.Icc p.Plow (p.q * p.D2)) :
    p.VA P = ∑ M ∈ Finset.Icc 1 2,
      (∑ s : State,
        p.prior s * p.probBelow s (p.θstar P) ^ M *
          (1 - p.probBelow s (p.θstar P)) ^ (2 - M)) *
        (Nat.choose 2 M : ℝ) * (M : ℝ) * (p.D1 / P) * p.Pi M P := by
  obtain ⟨ht, hb⟩ := price_bounds p hp P hP
  obtain ⟨_, _, _, _, hbg, ha, ha', _⟩ := hp
  have hα := sub_pos.mpr ha'
  have hbG := sub_pos.mpr hb
  have hbB := sub_pos.mpr (hbg.trans hb)
  have htG := sub_pos.mpr ht
  have htB := sub_pos.mpr (hbg.trans ht)
  have hk : 0 < p.κ := by
    unfold Params.κ
    positivity
  unfold Params.VA
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hm := (Finset.mem_Icc.mp hM).2
  have hcoef :
      p.α * (p.θbar - p.θstar P) ^ (2 - M) / (p.θbar - p.θG) ^ 2 =
      (1 - p.α) * (p.θbar - p.θstar P) ^ (2 - M) / (p.θbar - p.θB) ^ 2 * p.κ := by
    unfold Params.κ
    field_simp
  rw [both_states, both_states]
  simp only [Params.prior, Params.probBelow, Params.lower, Params.Pi, Params.ωB,
    Params.ωG, ← mul_assoc]
  rw [run_weight _ _ _ _ hbB M hm, run_weight _ _ _ _ hbG M hm, hcoef,
    mul_assoc _ p.κ ((p.θstar P - p.θG) ^ M)]
  apply posterior_average
  positivity
