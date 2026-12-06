-- Prove2me | Definitions.hex_ce.hex_ca.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowZero
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowZero
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:36:48.912272+00:00
-- url     : https://prove2.me/theorems/ceca5fdb-aa81-5dc7-b4ca-2629a06e072c
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowZero
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowZero` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowZero of the rnote repository at 10f18208.

import Definitions.hex_fb.hex_bf.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowExceptional

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Entry 8.2.2: the exceptional parameter a = 0 (dot design §2b): closed form of the linear
coefficient on six-blocks, its uniform lower bound at the zero phases, and large-j nonvanishing. -/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowExceptional

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowBound

lemma tp_zero_block (q a : ℂ) (n r : ℕ) : tp q a (6 * n + r) 0 = tp q a r 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 6 * (n + 1) + r = (6 * n + r) + 6 by ring, tp_zero_periodic, ih]

/-- Closed form of the linear coefficient for `a = 0`, on blocks of six. -/
lemma lin_closed_zero (q : ℂ) : ∀ n : ℕ,
    lin q 0 (6 * n) * (1 - q ^ 3) = -q ^ 2 + q ^ 2 * q ^ (6 * n) ∧
    lin q 0 (6 * n + 1) * (1 - q ^ 3) = q - q ^ 3 * q ^ (6 * n + 1) ∧
    lin q 0 (6 * n + 2) * (1 - q ^ 3) = q * (q + 1) - q ^ 2 * (q + 1) * q ^ (6 * n + 2) ∧
    lin q 0 (6 * n + 3) * (1 - q ^ 3) = q ^ 2 - q ^ 2 * q ^ (6 * n + 3) ∧
    lin q 0 (6 * n + 4) * (1 - q ^ 3) = -q + q ^ 3 * q ^ (6 * n + 4) ∧
    lin q 0 (6 * n + 5) * (1 - q ^ 3) = -q * (q + 1) + q ^ 2 * (q + 1) * q ^ (6 * n + 5) := by
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := tp_zero_values q 0
  have hrec : ∀ k, lin q 0 (k + 2) = q * tp q 0 (k + 1) 0 + q * lin q 0 (k + 1) - q ^ 2 * lin q 0 k :=
    fun k => rfl
  have bb : ∀ n r, tp q 0 (6 * n + r) 0 = tp q 0 r 0 := tp_zero_block q 0
  have step : ∀ k (X Y : ℂ), lin q 0 k * (1 - q ^ 3) = X →
      lin q 0 (k + 1) * (1 - q ^ 3) = Y →
      lin q 0 (k + 2) * (1 - q ^ 3) = q * tp q 0 (k + 1) 0 * (1 - q ^ 3) + q * Y - q ^ 2 * X := by
    intro k X Y h h'
    rw [hrec]; linear_combination q * h' - q ^ 2 * h
  intro n
  induction n with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, pow_zero, mul_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try simp [lin, tp])
    all_goals ring
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    have e6 := step (6 * n + 4) _ _ h4 h5
    have e6' : lin q 0 (6 * (n + 1)) * (1 - q ^ 3) = -q ^ 2 + q ^ 2 * q ^ (6 * (n + 1)) := by
      rw [show 6 * (n + 1) = 6 * n + 4 + 2 by ring, e6,
        show 6 * n + 4 + 1 = 6 * n + 5 by ring, bb, b5]
      ring
    have e7 := step (6 * n + 5) _ (-q ^ 2 + q ^ 2 * q ^ (6 * (n + 1))) h5
      (by rw [show 6 * n + 5 + 1 = 6 * (n + 1) by ring]; exact e6')
    have e7' : lin q 0 (6 * (n + 1) + 1) * (1 - q ^ 3) = q - q ^ 3 * q ^ (6 * (n + 1) + 1) := by
      rw [show 6 * (n + 1) + 1 = 6 * n + 5 + 2 by ring, e7,
        show 6 * n + 5 + 1 = 6 * (n + 1) + 0 by ring, bb, b0]
      ring
    have e8 := step (6 * (n + 1)) _ _ e6' e7'
    have e8' : lin q 0 (6 * (n + 1) + 2) * (1 - q ^ 3) =
        q * (q + 1) - q ^ 2 * (q + 1) * q ^ (6 * (n + 1) + 2) := by
      rw [e8, bb, b1]; ring
    have e9 := step (6 * (n + 1) + 1) _ _ e7' e8'
    have e9' : lin q 0 (6 * (n + 1) + 3) * (1 - q ^ 3) = q ^ 2 - q ^ 2 * q ^ (6 * (n + 1) + 3) := by
      rw [show 6 * (n + 1) + 3 = 6 * (n + 1) + 1 + 2 by ring, e9,
        show 6 * (n + 1) + 1 + 1 = 6 * (n + 1) + 2 by ring, bb, b2]; ring
    have e10 := step (6 * (n + 1) + 2) _ _ e8' e9'
    have e10' : lin q 0 (6 * (n + 1) + 4) * (1 - q ^ 3) = -q + q ^ 3 * q ^ (6 * (n + 1) + 4) := by
      rw [show 6 * (n + 1) + 4 = 6 * (n + 1) + 2 + 2 by ring, e10,
        show 6 * (n + 1) + 2 + 1 = 6 * (n + 1) + 3 by ring, bb, b3]; ring
    have e11 := step (6 * (n + 1) + 3) _ _ e9' e10'
    have e11' : lin q 0 (6 * (n + 1) + 5) * (1 - q ^ 3) =
        -q * (q + 1) + q ^ 2 * (q + 1) * q ^ (6 * (n + 1) + 5) := by
      rw [show 6 * (n + 1) + 5 = 6 * (n + 1) + 3 + 2 by ring, e11,
        show 6 * (n + 1) + 3 + 1 = 6 * (n + 1) + 4 by ring, bb, b4]; ring
    exact ⟨e6', e7', e8', e9', e10', e11'⟩


lemma one_sub_q_cube_ne (q : ℂ) (hq : ‖q‖ < 1) : (1 : ℂ) - q ^ 3 ≠ 0 := by
  intro h
  have h3 : q ^ 3 = 1 := by linear_combination -h
  have : ‖q ^ 3‖ = 1 := by rw [h3, norm_one]
  rw [norm_pow] at this
  have : ‖q‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  linarith

/-- For `a = 0`, at the zero phases `k ≡ 2 (mod 3)` the linear coefficient is uniformly large. -/
lemma lin_zero_lower (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k % 3 = 2) :
    ‖q‖ * ‖1 + q‖ * (1 - ‖q‖) ≤ ‖lin q 0 k‖ * ‖1 - q ^ 3‖ := by
  have key : lin q 0 k * (1 - q ^ 3) = q * (1 + q) * (1 - q ^ (k + 1)) ∨
      lin q 0 k * (1 - q ^ 3) = -(q * (1 + q) * (1 - q ^ (k + 1))) := by
    obtain ⟨n, r, hr, rfl⟩ : ∃ n r, r < 6 ∧ k = 6 * n + r := ⟨k / 6, k % 6, Nat.mod_lt _ (by norm_num),
      (Nat.div_add_mod k 6).symm⟩
    obtain ⟨_, _, h2, _, _, h5⟩ := lin_closed_zero q n
    have hr' : r = 2 ∨ r = 5 := by omega
    rcases hr' with rfl | rfl
    · left; rw [h2]; ring
    · right; rw [h5]; ring
  have hpow : ‖q ^ (k + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
  have hb : 1 - ‖q‖ ≤ ‖1 - q ^ (k + 1)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (q ^ (k + 1)); rw [norm_one] at this; linarith
  have hnorm : ‖lin q 0 k‖ * ‖1 - q ^ 3‖ = ‖q‖ * ‖1 + q‖ * ‖1 - q ^ (k + 1)‖ := by
    rw [← norm_mul]
    rcases key with h | h <;> rw [h] <;> simp [norm_mul, norm_neg]
  rw [hnorm]
  have : 0 ≤ ‖q‖ * ‖1 + q‖ := by positivity
  exact mul_le_mul_of_nonneg_left hb this

/-- **Large-`j` regime for `a = 0`**: eventually in `j`, `tp q 0 k (q ^ j) ≠ 0` for every `k`. -/
theorem tp_eventually_ne_zero_param (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, tp q 0 k (q ^ j) ≠ 0 := by
  obtain ⟨C, hC0, hC⟩ := tp_uniform_bound q 0 hq
  obtain ⟨C₂, hC₂0, hC₂⟩ := tp_second_order q 0 hq
  have hden : 0 < ‖1 - q ^ 3‖ := norm_pos_iff.mpr (one_sub_q_cube_ne q hq)
  have h1q : 0 < ‖1 + q‖ := norm_pos_iff.mpr (by
    intro h
    have : q = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hq; exact lt_irrefl _ hq)
  set δ := ‖q‖ * ‖1 + q‖ * (1 - ‖q‖) / ‖1 - q ^ 3‖ with hδ
  have hδpos : 0 < δ := by
    have : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have : 0 < 1 - ‖q‖ := by linarith
    positivity
  have hε : 0 < min 1 (min (1 / (C + 1)) (δ / (C₂ + 1))) :=
    lt_min one_pos (lt_min (by positivity) (by positivity))
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj k
  set x := q ^ j with hxdef
  have hxn : ‖x‖ = ‖q‖ ^ j := norm_pow q j
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (pow_ne_zero _ hq0)
  have hx1 : ‖x‖ ≤ 1 := by rw [hxn]; exact hj.le.trans (min_le_left _ _)
  have hx2 : ‖x‖ < 1 / (C + 1) := by rw [hxn]; exact hj.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : ‖x‖ < δ / (C₂ + 1) := by rw [hxn]; exact hj.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  intro hzero
  by_cases hk : k % 3 = 2
  · -- zero phase: linear term dominates
    have hb : tp q 0 k 0 = 0 := by
      rw [tp_zero_mod]; obtain ⟨_, _, h2, _, _, h5⟩ := tp_zero_values q 0
      have : k % 6 = 2 ∨ k % 6 = 5 := by omega
      rcases this with h | h <;> rw [h] <;> simp_all
    have hr := hC₂ k x hx1
    simp only [hzero, hb, sub_zero, zero_sub, norm_neg, norm_mul] at hr
    have hl := lin_zero_lower q hq k hk
    have hlin : δ ≤ ‖lin q 0 k‖ := by rw [hδ, div_le_iff₀ hden]; linarith
    have : C₂ * ‖x‖ < δ := by
      have : (C₂ + 1) * ‖x‖ < δ := by rw [lt_div_iff₀ (by positivity)] at hx3; linarith
      nlinarith
    nlinarith
  · -- nonzero phase: constant term has norm one
    have hb : ‖tp q 0 k 0‖ = 1 := by
      rw [tp_zero_mod]; obtain ⟨h0, h1, _, h3, h4, _⟩ := tp_zero_values q 0
      have : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 3 ∨ k % 6 = 4 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> simp_all
    have hr := hC k x hx1
    rw [hzero, zero_sub, norm_neg, hb] at hr
    have : (C + 1) * ‖x‖ < 1 := by rw [lt_div_iff₀ (by positivity)] at hx2; linarith
    nlinarith

end RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowExceptional


