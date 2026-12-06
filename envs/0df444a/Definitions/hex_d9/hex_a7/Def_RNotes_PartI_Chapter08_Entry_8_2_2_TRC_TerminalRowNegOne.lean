-- Prove2me | Definitions.hex_d9.hex_a7.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowNegOne
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowNegOne
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:38:06.343782+00:00
-- url     : https://prove2.me/theorems/d9a7aa0b-f383-548a-9fa2-673f19c5048b
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowNegOne
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowNegOne` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowNegOne of the rnote repository at 10f18208.

import Definitions.hex_ce.hex_ca.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowZero

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Entry 8.2.2: the exceptional parameter a = -1 (dot design §2c), large gaps.
Closed form of the linear coefficient on six-blocks and large-`j` nonvanishing for all gaps
`k ≥ K₀`.  The finitely many small gaps (where the linear coefficient can vanish, e.g. gap 4 at a
real `q ∈ (-1,0)`) still need dot's finite-gap argument. -/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowExceptional

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowBound

lemma lin_closed_negone (q : ℂ) : ∀ n : ℕ,
    lin q (-1) (6 * n) * (1 - q ^ 3) = q - q * q ^ (6 * n) ∧
    lin q (-1) (6 * n + 1) * (1 - q ^ 3) = q * (q + 1) - q * (q ^ 2 + 1) * q ^ (6 * n + 1) ∧
    lin q (-1) (6 * n + 2) * (1 - q ^ 3) = q ^ 2 - q ^ 3 * q ^ (6 * n + 2) ∧
    lin q (-1) (6 * n + 3) * (1 - q ^ 3) = -q + q * q ^ (6 * n + 3) ∧
    lin q (-1) (6 * n + 4) * (1 - q ^ 3) = -q * (q + 1) + q * (q ^ 2 + 1) * q ^ (6 * n + 4) ∧
    lin q (-1) (6 * n + 5) * (1 - q ^ 3) = -q ^ 2 + q ^ 3 * q ^ (6 * n + 5) := by
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := tp_zero_values q (-1)
  have hrec : ∀ k, lin q (-1) (k + 2) =
      q * tp q (-1) (k + 1) 0 + q * lin q (-1) (k + 1) - q ^ 2 * lin q (-1) k := fun k => rfl
  have bb : ∀ n r, tp q (-1) (6 * n + r) 0 = tp q (-1) r 0 := tp_zero_block q (-1)
  have step : ∀ k (X Y : ℂ), lin q (-1) k * (1 - q ^ 3) = X →
      lin q (-1) (k + 1) * (1 - q ^ 3) = Y →
      lin q (-1) (k + 2) * (1 - q ^ 3) = q * tp q (-1) (k + 1) 0 * (1 - q ^ 3) + q * Y - q ^ 2 * X := by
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
    have e6' : lin q (-1) (6 * (n + 1)) * (1 - q ^ 3) = q - q * q ^ (6 * (n + 1)) := by
      rw [show 6 * (n + 1) = 6 * n + 4 + 2 by ring, e6,
        show 6 * n + 4 + 1 = 6 * n + 5 by ring, bb, b5]
      ring
    have e7 := step (6 * n + 5) _ (q - q * q ^ (6 * (n + 1))) h5
      (by rw [show 6 * n + 5 + 1 = 6 * (n + 1) by ring]; exact e6')
    have e7' : lin q (-1) (6 * (n + 1) + 1) * (1 - q ^ 3) =
        q * (q + 1) - q * (q ^ 2 + 1) * q ^ (6 * (n + 1) + 1) := by
      rw [show 6 * (n + 1) + 1 = 6 * n + 5 + 2 by ring, e7,
        show 6 * n + 5 + 1 = 6 * (n + 1) + 0 by ring, bb, b0]
      ring
    have e8 := step (6 * (n + 1)) _ _ e6' e7'
    have e8' : lin q (-1) (6 * (n + 1) + 2) * (1 - q ^ 3) = q ^ 2 - q ^ 3 * q ^ (6 * (n + 1) + 2) := by
      rw [e8, bb, b1]; ring
    have e9 := step (6 * (n + 1) + 1) _ _ e7' e8'
    have e9' : lin q (-1) (6 * (n + 1) + 3) * (1 - q ^ 3) = -q + q * q ^ (6 * (n + 1) + 3) := by
      rw [show 6 * (n + 1) + 3 = 6 * (n + 1) + 1 + 2 by ring, e9,
        show 6 * (n + 1) + 1 + 1 = 6 * (n + 1) + 2 by ring, bb, b2]; ring
    have e10 := step (6 * (n + 1) + 2) _ _ e8' e9'
    have e10' : lin q (-1) (6 * (n + 1) + 4) * (1 - q ^ 3) =
        -q * (q + 1) + q * (q ^ 2 + 1) * q ^ (6 * (n + 1) + 4) := by
      rw [show 6 * (n + 1) + 4 = 6 * (n + 1) + 2 + 2 by ring, e10,
        show 6 * (n + 1) + 2 + 1 = 6 * (n + 1) + 3 by ring, bb, b3]; ring
    have e11 := step (6 * (n + 1) + 3) _ _ e9' e10'
    have e11' : lin q (-1) (6 * (n + 1) + 5) * (1 - q ^ 3) = -q ^ 2 + q ^ 3 * q ^ (6 * (n + 1) + 5) := by
      rw [show 6 * (n + 1) + 5 = 6 * (n + 1) + 3 + 2 by ring, e11,
        show 6 * (n + 1) + 3 + 1 = 6 * (n + 1) + 4 by ring, bb, b4]; ring
    exact ⟨e6', e7', e8', e9', e10', e11'⟩

/-- For `a = -1`, at zero phases `k ≡ 1 (mod 3)`, the linear coefficient is large once
`‖q‖ ^ k ≤ ‖1 + q‖ / 4`. -/
lemma lin_negone_lower (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k % 3 = 1)
    (hsmall : ‖q‖ ^ k ≤ ‖1 + q‖ / 4) :
    ‖q‖ * ‖1 + q‖ / 2 ≤ ‖lin q (-1) k‖ * ‖1 - q ^ 3‖ := by
  have key : lin q (-1) k * (1 - q ^ 3) = q * ((1 + q) - (1 + q ^ 2) * q ^ k) ∨
      lin q (-1) k * (1 - q ^ 3) = -(q * ((1 + q) - (1 + q ^ 2) * q ^ k)) := by
    obtain ⟨n, r, hr, rfl⟩ : ∃ n r, r < 6 ∧ k = 6 * n + r := ⟨k / 6, k % 6, Nat.mod_lt _ (by norm_num),
      (Nat.div_add_mod k 6).symm⟩
    obtain ⟨_, h1, _, _, h4, _⟩ := lin_closed_negone q n
    have hr' : r = 1 ∨ r = 4 := by omega
    rcases hr' with rfl | rfl
    · left; rw [h1]; ring
    · right; rw [h4]; ring
  have h2 : ‖1 + q ^ 2‖ ≤ 2 := by
    calc ‖1 + q ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ 2‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one, norm_pow]; nlinarith [norm_nonneg q]
  have hinner : ‖1 + q‖ / 2 ≤ ‖(1 + q) - (1 + q ^ 2) * q ^ k‖ := by
    have := norm_sub_norm_le (1 + q) ((1 + q ^ 2) * q ^ k)
    have hm : ‖(1 + q ^ 2) * q ^ k‖ ≤ ‖1 + q‖ / 2 := by
      rw [norm_mul, norm_pow]
      calc ‖1 + q ^ 2‖ * ‖q‖ ^ k ≤ 2 * (‖1 + q‖ / 4) := by
            gcongr
        _ = ‖1 + q‖ / 2 := by ring
    linarith
  have hnorm : ‖lin q (-1) k‖ * ‖1 - q ^ 3‖ = ‖q‖ * ‖(1 + q) - (1 + q ^ 2) * q ^ k‖ := by
    rw [← norm_mul]
    rcases key with h | h <;> rw [h] <;> simp [norm_mul, norm_neg]
  rw [hnorm]
  calc ‖q‖ * ‖1 + q‖ / 2 = ‖q‖ * (‖1 + q‖ / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hinner (norm_nonneg q)

/-- **Large-`j` regime for `a = -1`, large gaps**: there is `K₀` such that eventually in `j`,
`tp q (-1) k (q ^ j) ≠ 0` for every gap `k ≥ K₀`. -/
theorem tp_eventually_ne_negone_large (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ K₀ : ℕ, ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, K₀ ≤ k → tp q (-1) k (q ^ j) ≠ 0 := by
  have h1q : 0 < ‖1 + q‖ := norm_pos_iff.mpr (by
    intro h
    have : q = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hq; exact lt_irrefl _ hq)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  obtain ⟨K₀, hK₀⟩ := (hlim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ‖1 + q‖ / 4))).exists
  refine ⟨K₀, ?_⟩
  obtain ⟨C, hC0, hC⟩ := tp_uniform_bound q (-1) hq
  obtain ⟨C₂, hC₂0, hC₂⟩ := tp_second_order q (-1) hq
  have hden : 0 < ‖1 - q ^ 3‖ := norm_pos_iff.mpr (one_sub_q_cube_ne q hq)
  set δ := ‖q‖ * ‖1 + q‖ / 2 / ‖1 - q ^ 3‖ with hδ
  have hδpos : 0 < δ := by
    have : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    positivity
  have hε : 0 < min 1 (min (1 / (C + 1)) (δ / (C₂ + 1))) :=
    lt_min one_pos (lt_min (by positivity) (by positivity))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj k hk
  set x := q ^ j with hxdef
  have hxn : ‖x‖ = ‖q‖ ^ j := norm_pow q j
  have hx1 : ‖x‖ ≤ 1 := by rw [hxn]; exact hj.le.trans (min_le_left _ _)
  have hx2 : ‖x‖ < 1 / (C + 1) := by
    rw [hxn]; exact hj.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : ‖x‖ < δ / (C₂ + 1) := by
    rw [hxn]; exact hj.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (pow_ne_zero _ hq0)
  intro hzero
  by_cases hk3 : k % 3 = 1
  · have hb : tp q (-1) k 0 = 0 := by
      rw [tp_zero_mod]; obtain ⟨_, h1, _, _, h4, _⟩ := tp_zero_values q (-1)
      have : k % 6 = 1 ∨ k % 6 = 4 := by omega
      rcases this with h | h <;> rw [h] <;> simp_all
    have hsmall : ‖q‖ ^ k ≤ ‖1 + q‖ / 4 :=
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le hk).trans hK₀.le
    have hr := hC₂ k x hx1
    simp only [hzero, hb, sub_zero, zero_sub, norm_neg, norm_mul] at hr
    have hl := lin_negone_lower q hq k hk3 hsmall
    have hlin : δ ≤ ‖lin q (-1) k‖ := by rw [hδ, div_le_iff₀ hden]; linarith
    have : C₂ * ‖x‖ < δ := by
      have : (C₂ + 1) * ‖x‖ < δ := by rw [lt_div_iff₀ (by positivity)] at hx3; linarith
      nlinarith
    nlinarith
  · have hb : ‖tp q (-1) k 0‖ = 1 := by
      rw [tp_zero_mod]; obtain ⟨h0, _, h2, h3, _, h5⟩ := tp_zero_values q (-1)
      have : k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 5 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> simp_all <;> norm_num
    have hr := hC k x hx1
    rw [hzero, zero_sub, norm_neg, hb] at hr
    have : (C + 1) * ‖x‖ < 1 := by rw [lt_div_iff₀ (by positivity)] at hx2; linarith
    nlinarith

end RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowExceptional


