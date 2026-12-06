-- Prove2me | Definitions.hex_97.hex_b6.Def_RNotes_PartI_Chapter12_CubicPF
-- name    : RNotes_PartI_Chapter12_CubicPF
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:59:13.495725+00:00
-- url     : https://prove2.me/theorems/97b6b1e0-89cd-504e-87f0-156cb8e6a118
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.CubicPF
-- statement:
--   Support module `RNotes.PartI.Chapter12.CubicPF` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 52 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.CubicPF of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_9f.hex_d8.Def_RNotes_PartI_Chapter12_Entry_12_2_2
import Definitions.hex_e4.hex_e7.Def_RNotes_PartIII_Chapter03_Entry_3_2_1
import Definitions.hex_f5.hex_ae.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Rank245
import Definitions.hex_68.hex_8d.Def_RNotes_PartII_Chapter07_Entry_7_2_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Full-locus rank and cubic dissection for Entry 12.3.5

The rank lemmas below reuse the proof in Entry_2_1_2_Rank245 at the pinned
source. Its rank_identity_gen uses the two norm hypotheses only to obtain
nonvanishing of two families of finite products. We replace these hypotheses
by the actual finite-product regularity assumptions. The reciprocal-theta
evaluation is the already proved Part III Entry 3.2.1 on its entire regular
locus; no open Chapter 12 theorem is invoked.
-/

namespace RNotes.PartI.Chapter12.CubicPF

open RNotes
open RNotes.PartI.Chapter12.PF
open RNotes.PartII.Chapter04
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open RNotes.PartII.Chapter04.Entry_4_2_16.Watson
open RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245
  (rankTerm rankSeries rankUnilateral eulerTerm eulerSeries)
open Filter Topology
open scoped BigOperators

noncomputable section

local notation "LTerm" => RNotes.PartI.Chapter12.Entry_12_2_2.term
local notation "LSeries" => RNotes.PartI.Chapter12.Entry_12_2_2.series
local notation "Reg" => RNotes.PartIII.Chapter03.Entry_3_2_1.RegularDomain

/-! ## Pinned rank proof infrastructure, copied into the local namespace
because the original lemmas are private. -/

private theorem sourceExponent_cast (n : ℕ) :
    ((Entry_4_2_16.sourceExponent n : ℕ) : ℤ) =
      (n : ℤ) * (3 * (n : ℤ) + 1) / 2 := by
  rw [Entry_4_2_16.sourceExponent_eq_printed, Int.natCast_ediv]
  norm_cast

/-- The source power equals the theta term. -/
private theorem sourcePower_eq_theta (Q : ℂ) (n : ℕ) :
    Q ^ Entry_4_2_16.sourceExponent n =
      thetaNatTerm (Q ^ 2) (Q ^ 3) n := by
  simpa using
    (RNotes.PartII.Chapter04.Entry_4_2_3.sourceWeight_eq_theta
      (1 : ℂ) Q n)

/-- The rank term for natural numbers. -/
private theorem rankTerm_natCast (z Q : ℂ) (n : ℕ) :
    rankTerm z Q (n : ℤ) =
      (-1 : ℂ) ^ n * Q ^ Entry_4_2_16.sourceExponent n /
        (1 - z * Q ^ n) := by
  unfold rankTerm
  rw [← sourceExponent_cast n]
  simp only [zpow_natCast]

/-- The exponent identity for negative indices. -/
private theorem rank_exponent_neg (n : ℤ) :
    (-n) * (3 * (-n) + 1) / 2 + n =
      n * (3 * n + 1) / 2 := by
  ring_nf
  omega

/-- The rank term for negative indices. -/
private theorem rankTerm_negNatCast
    (z Q : ℂ) (hQ0 : Q ≠ 0) (n : ℕ) :
    rankTerm z Q (-(n : ℤ)) =
      (-1 : ℂ) ^ n * Q ^ Entry_4_2_16.sourceExponent n /
        (Q ^ n - z) := by
  unfold rankTerm

  have hsign : (-1 : ℂ) ^ (-(n : ℤ)) = (-1 : ℂ) ^ n := by
    rw [zpow_neg, zpow_natCast]
    have h : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, Nat.add_comm]
      have : n + n = 2 * n := by ring
      rw [this, pow_mul]
      norm_num
    rw [inv_eq_of_mul_eq_one_right h]

  have hQn0 : Q ^ n ≠ 0 := pow_ne_zero n hQ0

  have hden : (1 : ℂ) - z * Q ^ (-(n : ℤ)) = (Q ^ n - z) / Q ^ n := by
    rw [zpow_neg, zpow_natCast]
    field_simp [hQn0]

  rw [hsign, hden]
  rw [div_div_eq_mul_div]

  have hexp : (-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (n : ℤ) =
      (n : ℤ) * (3 * (n : ℤ) + 1) / 2 := by
    ring_nf
    omega

  have hpow : Q ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (n : ℤ)) =
      Q ^ ((n : ℤ) * (3 * (n : ℤ) + 1) / 2) := by
    rw [hexp]

  have hsplit : Q ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (n : ℤ)) =
      Q ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2) * Q ^ (n : ℤ) := by
    rw [zpow_add₀ hQ0]

  have hcast : Q ^ (n : ℤ) = Q ^ n := by
    rw [zpow_natCast]

  rw [← hcast]
  rw [mul_assoc]
  rw [← hsplit]
  rw [hpow]
  rw [← sourceExponent_cast n]
  rw [zpow_natCast]

/-! ## Helper lemmas for summability -/

/-- The Euler term for natural indices. -/
private theorem eulerTerm_natCast (Q : ℂ) (n : ℕ) :
    eulerTerm Q (n : ℤ) =
      (-1 : ℂ) ^ n * Q ^ Entry_4_2_16.sourceExponent n := by
  unfold eulerTerm
  rw [← sourceExponent_cast n]
  simp only [zpow_natCast]

/-- The negative Euler exponent is a genuine natural exponent. -/
private theorem euler_neg_exponent_cast (n : ℕ) :
    (-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 =
      ((Nat.choose n 2 + n ^ 2 : ℕ) : ℤ) := by
  cases n with
  | zero => norm_num
  | succ n =>
    simp [Nat.choose_two_right, Nat.succ_eq_add_one]
    ring_nf
    omega

/-- The Euler term for reflected natural indices. -/
private theorem eulerTerm_negNatCast (Q : ℂ) (n : ℕ) :
    eulerTerm Q (-(n : ℤ)) =
      (-1 : ℂ) ^ n * Q ^ (Nat.choose n 2 + n ^ 2) := by
  unfold eulerTerm

  have hsign : (-1 : ℂ) ^ (-(n : ℤ)) = (-1 : ℂ) ^ n := by
    rw [zpow_neg, zpow_natCast]
    have h : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, Nat.add_comm]
      have : n + n = 2 * n := by ring
      rw [this, pow_mul]
      norm_num
    rw [inv_eq_of_mul_eq_one_right h]

  rw [hsign, euler_neg_exponent_cast n, zpow_natCast]

/-- Absolute summability of the common positive quadratic numerator. -/
private theorem sourcePower_norm_summable
    (Q : ℂ) (hQ : ‖Q‖ < 1) :
    Summable
      (fun n : ℕ => ‖Q ^ Entry_4_2_16.sourceExponent n‖) := by
  have hQ3 : ‖Q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
  have htheta :=
    (summable_thetaNatTerm (Q ^ 2) (Q ^ 3) hQ3).norm
  exact htheta.congr fun n =>
    congrArg norm (sourcePower_eq_theta Q n).symm

private theorem rankTerm_summable
    (z Q : ℂ)
    (hz0 : z ≠ 0)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    Summable (fun n : ℤ => rankTerm z Q n) := by
  have hsource := sourcePower_norm_summable Q hQ
  have hQpow : Tendsto (fun n : ℕ => ‖Q‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ

  rw [summable_int_iff_summable_nat_and_neg]
  constructor

  · -- n >= 0: 1 - z Q^n tends to 1.
    have hmajor :
        Summable (fun n : ℕ =>
          (2 : ℝ) * ‖Q ^ Entry_4_2_16.sourceExponent n‖) :=
      hsource.mul_left 2

    have hscale :
        Tendsto (fun n : ℕ => ‖z‖ * ‖Q‖ ^ n) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds.mul hQpow :
          Tendsto (fun n : ℕ => ‖z‖ * ‖Q‖ ^ n)
            atTop (𝓝 (‖z‖ * 0)))

    have hev :
        ∀ᶠ n : ℕ in atTop, ‖z‖ * ‖Q‖ ^ n ≤ (1 / 2 : ℝ) :=
      hscale.eventually
        (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))

    apply hmajor.of_norm_bounded_eventually_nat
    filter_upwards [hev] with n hn

    have hmul : ‖z * Q ^ n‖ ≤ (1 / 2 : ℝ) := by
      simpa only [norm_mul, norm_pow] using hn

    have hdenLower :
        (1 / 2 : ℝ) ≤ ‖1 - z * Q ^ n‖ := by
      calc
        (1 / 2 : ℝ) ≤ 1 - ‖z * Q ^ n‖ := by
          linarith
        _ = ‖(1 : ℂ)‖ - ‖z * Q ^ n‖ := by simp
        _ ≤ ‖1 - z * Q ^ n‖ :=
          norm_sub_norm_le (1 : ℂ) (z * Q ^ n)

    rw [rankTerm_natCast z Q n, norm_div, norm_mul]
    simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖Q‖ ^ Entry_4_2_16.sourceExponent n /
            ‖1 - z * Q ^ n‖
          ≤
        ‖Q‖ ^ Entry_4_2_16.sourceExponent n / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left
          (pow_nonneg (norm_nonneg Q) _)
          (by norm_num)
          hdenLower
      _ = 2 * ‖Q‖ ^ Entry_4_2_16.sourceExponent n := by ring

  · -- n < 0, written as -m: Q^m - z tends to -z.
    let c : ℝ := ‖z‖ / 2
    have hzpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
    have hc : 0 < c := by
      dsimp [c]
      positivity

    have hmajor :
        Summable (fun n : ℕ =>
          (1 / c) * ‖Q ^ Entry_4_2_16.sourceExponent n‖) :=
      hsource.mul_left (1 / c)

    have hev : ∀ᶠ n : ℕ in atTop, ‖Q‖ ^ n ≤ c :=
      hQpow.eventually (eventually_le_nhds hc)

    apply hmajor.of_norm_bounded_eventually_nat
    filter_upwards [hev] with n hn

    have hQn : ‖Q ^ n‖ ≤ c := by
      simpa only [norm_pow] using hn

    have hdenLower : c ≤ ‖Q ^ n - z‖ := by
      have htri :
          ‖z‖ - ‖Q ^ n‖ ≤ ‖z - Q ^ n‖ :=
        norm_sub_norm_le z (Q ^ n)
      calc
        c ≤ ‖z‖ - ‖Q ^ n‖ := by
          change ‖z‖ / 2 ≤ ‖z‖ - ‖Q ^ n‖
          change ‖Q ^ n‖ ≤ ‖z‖ / 2 at hQn
          linarith
        _ ≤ ‖z - Q ^ n‖ := htri
        _ = ‖Q ^ n - z‖ := by
          rw [show z - Q ^ n = -(Q ^ n - z) by ring, norm_neg]

    rw [rankTerm_negNatCast z Q hQ0 n, norm_div, norm_mul]
    simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖Q‖ ^ Entry_4_2_16.sourceExponent n /
            ‖Q ^ n - z‖
          ≤
        ‖Q‖ ^ Entry_4_2_16.sourceExponent n / c :=
        div_le_div_of_nonneg_left
          (pow_nonneg (norm_nonneg Q) _)
          hc
          hdenLower
      _ =
        (1 / c) * ‖Q‖ ^ Entry_4_2_16.sourceExponent n := by ring

/-- The Euler series is absolutely summable. -/
private theorem eulerTerm_summable (Q : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (fun n : ℤ => eulerTerm Q n) := by
  have hsource := sourcePower_norm_summable Q hQ

  have hgauss :
      Summable (fun n : ℕ => ‖Q ^ (n ^ 2)‖) := by
    simpa using
      (Entry_4_2_1.summable_pow_mul_square
        (1 : ℝ) Q (by norm_num) hQ)

  rw [summable_int_iff_summable_nat_and_neg]
  constructor

  · apply hsource.of_norm_bounded
    intro n
    rw [eulerTerm_natCast Q n, norm_mul]
    simp

  · apply hgauss.of_norm_bounded
    intro n
    rw [eulerTerm_negNatCast Q n, norm_mul]
    simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact
      pow_le_pow_of_le_one
        (norm_nonneg Q) hQ.le
        (by omega : n ^ 2 ≤ Nat.choose n 2 + n ^ 2)

private theorem finiteQPoch_succ_shift (a q : ℂ) (m : ℕ) :
    Upstream.finiteQPoch a q (m + 1) = (1 - a) * Upstream.finiteQPoch (a * q) q m := by
  induction m with
  | zero => simp [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero]
  | succ m ih =>
    rw [Upstream.finiteQPoch_succ, ih, Upstream.finiteQPoch_succ]
    ring

private theorem rank_partial_fraction (z x : ℂ) (hz0 : z ≠ 0) (hx1 : 1 - x ≠ 0)
    (hzx : 1 - z * x ≠ 0) (hxz : x - z ≠ 0) :
    (1 - z) * (1 / (1 - z * x) + 1 / (x - z)) =
      (1 - x ^ 2) * ((1 - z) * (1 - 1 / z)) /
        ((1 - x) * ((1 - z * x) * (1 - x / z))) := by
  have hxz' : 1 - x / z ≠ 0 := by
    intro h; apply hxz
    field_simp at h
    linear_combination -h
  have hzx2 : z - x ≠ 0 := by intro h; apply hxz; linear_combination -h
  field_simp
  ring

 /-! ## Generalization of the pinned rank identity -/

private theorem rank_identity_all
    (z Q : ℂ)
    (hz1' : z ≠ 1) (hz0 : z ≠ 0)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hA : ∀ n : ℕ, Upstream.finiteQPoch (z * Q) Q n ≠ 0)
    (hB : ∀ n : ℕ, Upstream.finiteQPoch (Q / z) Q n ≠ 0)
    (hden : ∀ n : ℤ, 1 - z * Q ^ n ≠ 0) :
    qPochhammerInfinity Q Q * rankUnilateral z Q =
      (1 - z) * rankSeries z Q := by
  have H := Entry_4_2_16.clearedStatement_of_q_ne_zero (-z) (-1 / z) Q hQ hQ0
  unfold Entry_4_2_16.clearedStatement at H
  have hab : -z * (-1 / z) * Q = Q := by field_simp
  rw [hab] at H
  have ha : -(-z) * Q = z * Q := by ring
  have hb : -(-1 / z) * Q = Q / z := by field_simp
  have hQQ : ∀ n, Upstream.finiteQPoch Q Q n ≠ 0 :=
    fun n => finiteQPoch_ne_zero_of_norm_lt_one _ _ hQ hQ n
  have hDa : Entry_4_2_16.denominatorInfinity (-z) Q ≠ 0 :=
    Entry_4_2_16.denominatorInfinity_ne_zero _ _ hQ (by rw [ha]; exact hA)
  have hDb : Entry_4_2_16.denominatorInfinity (-1 / z) Q ≠ 0 :=
    Entry_4_2_16.denominatorInfinity_ne_zero _ _ hQ (by rw [hb]; exact hB)
  set D := Entry_4_2_16.denominatorInfinity (-z) Q *
    Entry_4_2_16.denominatorInfinity (-1 / z) Q with hD
  have hD0 : D ≠ 0 := mul_ne_zero hDa hDb
  have hsplit : ∀ n, D = (Upstream.finiteQPoch (z * Q) Q n *
      Upstream.finiteQPoch (Q / z) Q n) *
      (Entry_4_2_16.denominatorTail (-z) Q n * Entry_4_2_16.denominatorTail (-1 / z) Q n) := by
    intro n
    rw [hD, Entry_4_2_16.denominatorInfinity_eq_finite_mul_tail (-z) Q hQ n,
      Entry_4_2_16.denominatorInfinity_eq_finite_mul_tail (-1 / z) Q hQ n, ha, hb]
    ring
  have hpowab : ∀ n : ℕ, (-z) ^ n * (-1 / z) ^ n = 1 := by
    intro n
    rw [← mul_pow]
    have : -z * (-1 / z) = 1 := by field_simp
    rw [this, one_pow]
  -- left side
  have hL : Entry_4_2_16.clearedLeftSeries (-z) (-1 / z) Q = D * rankUnilateral z Q := by
    unfold Entry_4_2_16.clearedLeftSeries rankUnilateral
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold Entry_4_2_16.clearedLeftTerm
    rw [hsplit n, hpowab n]
    have h1 := hA n
    have h2 := hB n
    generalize Entry_4_2_16.denominatorTail (-z) Q n = tA
    generalize Entry_4_2_16.denominatorTail (-1 / z) Q n = tB
    field_simp
  -- right side, termwise
  set f : ℤ → ℂ := fun n => rankTerm z Q n with hf
  have hfs : Summable f := rankTerm_summable z Q hz0 hQ hQ0
  have hR : ∀ n : ℕ, Entry_4_2_16.clearedRightTerm (-z) (-1 / z) Q n =
      D * ((1 - z) * (f n + f (-(n : ℤ))) - if n = 0 then 1 else 0) := by
    intro n
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1')
    unfold Entry_4_2_16.clearedRightTerm
    rw [hf]; simp only
    rw [rankTerm_natCast, rankTerm_negNatCast z Q hQ0]
    have hneg1 : -(-1 / z) = 1 / z := by ring
    rw [neg_neg, hneg1]
    have hpw : ∀ m : ℕ, (-1 : ℂ) ^ m * (-z) ^ m * (-1 / z) ^ m = (-1) ^ m := by
      intro m; rw [mul_assoc, hpowab, mul_one]
    rcases n with _ | m
    · rw [hsplit 0]
      generalize Entry_4_2_16.denominatorTail (-z) Q 0 = tA
      generalize Entry_4_2_16.denominatorTail (-1 / z) Q 0 = tB
      simp only [vwpContinuation, Upstream.finiteQPoch_zero, Entry_4_2_16.sourceExponent,
        Entry_4_2_3.sourceExponent, pow_zero, mul_one, one_mul]
      norm_num
      field_simp
      ring
    · have hx1 : 1 - Q ^ (m + 1) ≠ 0 := by
        have hn : ‖Q ^ (m + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
        intro h
        have h' : Q ^ (m + 1) = 1 := by linear_combination -h
        rw [h'] at hn; norm_num at hn
      have hzx : 1 - z * Q ^ (m + 1) ≠ 0 := by
        have := hden ((m + 1 : ℕ) : ℤ)
        first | exact this | (have hsimpa_aux := this; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := this; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using this
      have hxz : Q ^ (m + 1) - z ≠ 0 := by
        have := hden (-((m + 1 : ℕ) : ℤ))
        intro h; apply this
        rw [zpow_neg, zpow_natCast, show Q ^ (m + 1) = z by linear_combination h]
        field_simp; ring
      have hpf := rank_partial_fraction z (Q ^ (m + 1)) hz0 hx1 hzx hxz
      rw [if_neg (Nat.succ_ne_zero m), sub_zero]
      have e1 : (1 - z) * ((-1) ^ (m + 1) * Q ^ Entry_4_2_16.sourceExponent (m + 1) /
          (1 - z * Q ^ (m + 1)) +
          (-1) ^ (m + 1) * Q ^ Entry_4_2_16.sourceExponent (m + 1) / (Q ^ (m + 1) - z)) =
          (-1) ^ (m + 1) * Q ^ Entry_4_2_16.sourceExponent (m + 1) *
            ((1 - z) * (1 / (1 - z * Q ^ (m + 1)) + 1 / (Q ^ (m + 1) - z))) := by ring
      rw [e1, hpf, hsplit (m + 1)]
      simp only [vwpContinuation]
      have hab1 : -z * (-1 / z) = 1 := by field_simp
      rw [hab1]
      rw [finiteQPoch_succ_shift z Q m, finiteQPoch_succ_shift (1 / z) Q m,
        Upstream.finiteQPoch_succ (z * Q) Q m, Upstream.finiteQPoch_succ (Q / z) Q m,
        Upstream.finiteQPoch_succ Q Q m]
      have e2 : (1 : ℂ) * Q = Q := one_mul Q
      have e3 : 1 / z * Q = Q / z := by ring
      rw [e2, e3]
      have hAm := hA m; have hBm := hB m; have hQm := hQQ m
      have hxz' : 1 - Q ^ (m + 1) / z ≠ 0 := by
        intro h; apply hxz; field_simp at h; linear_combination -h
      have e4 : Q / z * Q ^ m = Q ^ (m + 1) / z := by ring
      have e5 : z * Q * Q ^ m = z * Q ^ (m + 1) := by ring
      have e6 : Q * Q ^ m = Q ^ (m + 1) := by ring
      rw [e4, e5, e6]
      have hinv : (-1 / z) ^ (m + 1) = ((-z) ^ (m + 1))⁻¹ := by
        rw [← inv_pow]; congr 1; field_simp
      have hzm : (-z) ^ (m + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hz0)
      rw [hinv]
      generalize Entry_4_2_16.denominatorTail (-z) Q (m + 1) = tA
      generalize Entry_4_2_16.denominatorTail (-1 / z) Q (m + 1) = tB
      generalize (-z) ^ (m + 1) = P at hzm ⊢
      rw [show Q ^ (2 * (m + 1)) = (Q ^ (m + 1)) ^ 2 by ring]
      generalize Q ^ (m + 1) = x at hx1 hzx hxz hxz' ⊢
      have hzx2 : z - x ≠ 0 := by intro h; apply hxz; linear_combination -h
      have hzx3 : 1 - x * z ≠ 0 := by rw [mul_comm]; exact hzx
      field_simp
  have hRs : Entry_4_2_16.clearedRightSeries (-z) (-1 / z) Q =
      D * ((1 - z) * rankSeries z Q) := by
    unfold Entry_4_2_16.clearedRightSeries
    rw [tsum_congr hR, tsum_mul_left]
    congr 1
    have hs1 : Summable fun n : ℕ => (1 - z) * (f n + f (-(n : ℤ))) :=
      (hfs.nat_add_neg).mul_left _
    have hs2 : Summable fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp at hn; simp [hn])
    rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_nat_add_neg hfs, tsum_ite_eq]
    simp only [hf, rankSeries]
    have h0 : rankTerm z Q 0 = 1 / (1 - z) := by simp [rankTerm]
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1')
    rw [h0]; field_simp; ring
  rw [hL, hRs] at H
  have : D * (qPochhammerInfinity Q Q * rankUnilateral z Q) = D * ((1 - z) * rankSeries z Q) := by
    linear_combination H
  exact mul_left_cancel₀ hD0 this

private theorem qPochhammerInfinity_self_eq_euler (Q : ℂ) :
    qPochhammerInfinity Q Q =
      RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct Q := by
  unfold qPochhammerInfinity RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct
    RNotesQseries.PartI.Ch04.eulerPentagonalProductFactor qPochhammerFactor
  congr 1; funext n; ring

private theorem eulerSeries_eq (Q : ℂ) (hQ : ‖Q‖ < 1) :
    eulerSeries Q = qPochhammerInfinity Q Q := by
  rw [qPochhammerInfinity_self_eq_euler,
    RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct_eq_tsum' Q hQ]
  rfl

private theorem tsum_split_three (f : ℤ → ℂ) (hf : Summable f) :
    ∑' m : ℤ, f m = ∑' n : ℤ, f (3 * n) + ∑' n : ℤ, f (3 * n + 1) +
      ∑' n : ℤ, f (3 * n + 2) := by
  let e : Fin 3 × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv 3).symm
  have he : ∀ p : Fin 3 × ℤ, e p = 3 * p.2 + (p.1 : ℤ) := by
    intro p
    simp [e, Int.divModEquiv, mul_comm]
  have hs : Summable (f ∘ e) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f]
  change ∑' p : Fin 3 × ℤ, (f ∘ e) p = _
  rw [Summable.tsum_prod' hs (fun r => hs.prod_factor r), tsum_fintype, Fin.sum_univ_three]
  simp only [Function.comp_apply, he]
  norm_num

/-! ## Actual pole-free domain -/

private lemma regular_of_orbit (z Q : ℂ) (hQ : ‖Q‖ < 1)
    (hQ0 : Q ≠ 0) (hz0 : z ≠ 0) (horb : ∀ k : ℤ, z ≠ Q ^ k) :
    Reg z Q :=
  ⟨hQ, hQ0, hz0, fun k =>
    Entry_12_2_2.one_sub_c_mul_zpow_ne_zero hQ0 horb k⟩

private lemma orbit_of_regular {z Q : ℂ} (h : Reg z Q) :
    ∀ k : ℤ, z ≠ Q ^ k := by
  intro k he
  apply h.poleFree (-k)
  rw [he, ← zpow_add₀ h.qNeZero, add_neg_cancel, zpow_zero, sub_self]

private lemma finite_z {z Q : ℂ} (h : Reg z Q) (n : ℕ) :
    poch z Q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro k
  simpa only [qPochhammerFactor, zpow_natCast] using h.poleFree (k : ℤ)

private lemma finite_zQ {z Q : ℂ} (h : Reg z Q) (n : ℕ) :
    poch (z * Q) Q n ≠ 0 :=
  finiteQPoch_shift_ne_zero z Q (finite_z h) n

private lemma finite_Qz {z Q : ℂ} (h : Reg z Q) (n : ℕ) :
    poch (Q / z) Q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro k
  have hn := Entry_12_2_2.c_sub_pow_ne_zero (orbit_of_regular h) (k + 1)
  rw [qPochhammerFactor, show 1 - Q / z * Q ^ k = (z - Q ^ (k + 1)) / z by
    field_simp [h.zNeZero] <;> ring]
  exact div_ne_zero hn h.zNeZero

private lemma head_ne {z Q : ℂ} (h : Reg z Q) : 1 - z ≠ 0 := by
  simpa only [zpow_zero, mul_one] using h.poleFree 0

private lemma regular_cube {z q : ℂ} (h : Reg z q) : Reg z (q ^ 3) := by
  refine ⟨?_, pow_ne_zero 3 h.qNeZero, h.zNeZero, ?_⟩
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.qNorm (by norm_num)
  · intro k
    rw [← zpow_natCast q 3, ← zpow_mul]
    exact h.poleFree (3 * k)

private lemma regular_inverse {z q : ℂ} (h : Reg z q) : Reg (1 / z) q := by
  apply regular_of_orbit _ _ h.qNorm h.qNeZero (one_div_ne_zero h.zNeZero)
  intro k hk
  apply orbit_of_regular h (-k)
  rw [zpow_neg, ← hk, one_div, inv_inv]

/-! ## Reciprocal theta, already available on the full regular locus -/

private lemma reciprocal_theta {z q : ℂ} (h : Reg z q) :
    LSeries q z = pinf q q ^ 2 / (pinf z q * pinf (q / z) q) := by
  have H := RNotes.PartIII.Chapter03.Entry_3_2_1.normalized_of_regular z q h
  change LSeries q z =
    pinf q q ^ 2 / ((1 - z) * pinf (q * z) q * pinf (q / z) q) at H
  simp only [pinf] at H ⊢
  rw [RNotes.PartIII.Chapter03.Entry_3_2_1.qPochhammerInfinity_head_shift z q h.qNorm]
  exact H

/-! ## The two unilateral kernels -/

private def aTerm (z Q : ℂ) (n : ℕ) : ℂ :=
  Q ^ (n ^ 2) / (poch z Q (n + 1) * poch (Q / z) Q n)

private def bTerm (z Q : ℂ) (n : ℕ) : ℂ :=
  Q ^ (n ^ 2 + n) / (poch z Q (n + 1) * poch (Q / z) Q (n + 1))

private def gTerm (z Q : ℂ) (n : ℕ) : ℂ :=
  Q ^ (n ^ 2) / (poch z Q n * poch (Q / z) Q n)

private def A (z Q : ℂ) : ℂ := ∑' n : ℕ, aTerm z Q n
private def B (z Q : ℂ) : ℂ := ∑' n : ℕ, bTerm z Q n

private lemma a_summable {z Q : ℂ} (h : Reg z Q) :
    Summable (aTerm z Q) := by
  have hs := RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel_summable
    (1 : ℂ) z (Q / z) Q (fun n => n ^ 2) (fun n => n + 1) id
    h.qNorm (finite_z h) (finite_Qz h) (fun _ => le_rfl)
  refine hs.congr ?_
  intro n
  simp only [RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel,
    aTerm, poch, one_pow, one_mul, id_eq]

private lemma b_summable {z Q : ℂ} (h : Reg z Q) :
    Summable (bTerm z Q) := by
  have hs := RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel_summable
    (1 : ℂ) z (Q / z) Q (fun n => n ^ 2 + n)
    (fun n => n + 1) (fun n => n + 1) h.qNorm
    (finite_z h) (finite_Qz h) (fun n => by
      change n ^ 2 ≤ n ^ 2 + n
      omega)
  refine hs.congr ?_
  intro n
  simp only [RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel,
    bTerm, poch, one_pow, one_mul]

private lemma g_summable {z Q : ℂ} (h : Reg z Q) :
    Summable (gTerm z Q) := by
  have hs := RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel_summable
    (1 : ℂ) z (Q / z) Q (fun n => n ^ 2) id id
    h.qNorm (finite_z h) (finite_Qz h) (fun _ => le_rfl)
  refine hs.congr ?_
  intro n
  simp only [RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel,
    gTerm, poch, one_pow, one_mul, id_eq]

private lemma A_rank {z Q : ℂ} (h : Reg z Q) :
    pinf Q Q * A z Q = rankSeries z Q := by
  have hz1 : z ≠ 1 := by
    intro he
    exact head_ne h (by rw [he, sub_self])
  have hr := rank_identity_all z Q hz1 h.zNeZero h.qNorm h.qNeZero
    (finite_zQ h) (finite_Qz h) h.poleFree
  have hA : (1 - z) * A z Q = rankUnilateral z Q := by
    unfold A rankUnilateral
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold aTerm
    simp only [poch]
    rw [finiteQPoch_succ_head z Q n]
    field_simp [head_ne h, finite_zQ h n, finite_Qz h n] <;> ring
  rw [← hA] at hr
  apply mul_left_cancel₀ (head_ne h)
  calc
    (1 - z) * (pinf Q Q * A z Q) =
        pinf Q Q * ((1 - z) * A z Q) := by ring
    _ = _ := hr

/-- Exact finite telescope. Note the minus sign with the parameter z,
since the printed parameter is a=-z. -/
private lemma telescope_term {z Q : ℂ} (h : Reg z Q) (n : ℕ) :
    gTerm z Q n - gTerm z Q (n + 1) =
      aTerm z Q n - z * bTerm z Q n := by
  have h1 : 1 - z * Q ^ n ≠ 0 := by
    simpa only [zpow_natCast] using h.poleFree (n : ℤ)
  have h2 : 1 - (Q / z) * Q ^ n ≠ 0 := by
    have := Entry_12_2_2.c_sub_pow_ne_zero (orbit_of_regular h) (n + 1)
    rw [show 1 - (Q / z) * Q ^ n = (z - Q ^ (n + 1)) / z by
      field_simp [h.zNeZero] <;> ring]
    exact div_ne_zero this h.zNeZero
  have hP : Upstream.finiteQPoch z Q n ≠ 0 := finite_z h n
  have hR : Upstream.finiteQPoch (Q / z) Q n ≠ 0 := finite_Qz h n
  have hz := h.zNeZero
  have hdiff : z - Q * Q ^ n ≠ 0 := by
    rw [← pow_succ']
    exact Entry_12_2_2.c_sub_pow_ne_zero (orbit_of_regular h) (n + 1)
  have h2e : 1 - (Q / z) * Q ^ n = (z - Q * Q ^ n) / z := by
    field_simp [hz] <;> ring
  unfold gTerm aTerm bTerm
  simp only [poch, Upstream.finiteQPoch_succ]
  rw [show (n + 1) ^ 2 = n ^ 2 + n + n + 1 by ring]
  simp only [pow_add, pow_one]
  rw [h2e]
  generalize Q ^ n = t at h1 hdiff ⊢
  generalize Q ^ (n ^ 2) = u
  have hdiff' : -(Q * t) + z ≠ 0 := by
    simpa only [sub_eq_add_neg, add_comm] using hdiff
  field_simp [hP, hR, h1, hdiff, hdiff', hz] <;> ring

private lemma A_sub_zB {z Q : ℂ} (h : Reg z Q) : A z Q - z * B z Q = 1 := by
  have hg := g_summable h
  have hgs : Summable (fun n : ℕ => gTerm z Q (n + 1)) :=
    (summable_nat_add_iff 1).2 hg
  have ha := a_summable h
  have hb := (b_summable h).mul_left z
  have ht : (∑' n : ℕ, (gTerm z Q n - gTerm z Q (n + 1))) =
      (∑' n : ℕ, (aTerm z Q n - z * bTerm z Q n)) :=
    tsum_congr (telescope_term h)
  rw [hg.tsum_sub hgs, ha.tsum_sub hb, tsum_mul_left] at ht
  have hg0 : gTerm z Q 0 = 1 := by simp [gTerm]
  have hsplit := hg.tsum_eq_zero_add
  rw [hg0] at hsplit
  unfold A B
  linear_combination hsplit - ht

/-- The shifted rank sum has the exponent 3k(k+1)/2, instead of the
pentagonal exponent k(3k+1)/2. -/
private def sTerm (z Q : ℂ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * Q ^ (3 * k * (k + 1) / 2) / (1 - z * Q ^ k)

private def S (z Q : ℂ) : ℂ := ∑' k : ℤ, sTerm z Q k

private lemma rank_shift_exponent (k : ℤ) :
    k * (3 * k + 1) / 2 + k = 3 * k * (k + 1) / 2 := by
  have h : 3 * k * (k + 1) = k * (3 * k + 1) + 2 * k := by ring
  rw [h]
  omega

private lemma rank_sub_euler_eq {z Q : ℂ} (h : Reg z Q) (k : ℤ) :
    rankTerm z Q k - eulerTerm Q k = z * sTerm z Q k := by
  unfold rankTerm eulerTerm sTerm
  rw [← rank_shift_exponent k, zpow_add₀ h.qNeZero]
  field_simp [h.poleFree k] <;> ring

private lemma shifted_rank_eval {z Q : ℂ} (h : Reg z Q) :
    S z Q = pinf Q Q * B z Q := by
  have hr := rankTerm_summable z Q h.zNeZero h.qNorm h.qNeZero
  have he := eulerTerm_summable Q h.qNorm
  have hd : rankSeries z Q - eulerSeries Q = z * S z Q := by
    unfold rankSeries eulerSeries S
    rw [← hr.tsum_sub he, ← tsum_mul_left]
    exact tsum_congr (rank_sub_euler_eq h)
  rw [eulerSeries_eq Q h.qNorm, ← A_rank h] at hd
  have ht := A_sub_zB h
  apply mul_left_cancel₀ h.zNeZero
  linear_combination -hd + pinf Q Q * ht

/-! ## Dissection of the reciprocal-theta series modulo three -/

private lemma lterm_zpow (q z : ℂ) (k : ℤ) :
    LTerm q z k = (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2) /
      (1 - z * q ^ k) := by
  change (-1 : ℂ) ^ k * q ^ thetaForwardExponent k / (1 - z * q ^ k) =
    (-1 : ℂ) ^ k * q ^ thetaForwardInteger k / (1 - z * q ^ k)
  rw [← thetaForwardExponent_cast k, zpow_natCast]

private lemma tri_three (k : ℤ) :
    (3 * k) * (3 * k + 1) / 2 = 3 * (k * (3 * k + 1) / 2) := by
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
  have h1 : k * (3 * k + 1) = 2 * (t + k * k) := by nlinarith [ht]
  have h2 : (3 * k) * (3 * k + 1) = 2 * (3 * (t + k * k)) := by nlinarith [ht]
  rw [h1, h2]
  omega

private lemma tri_three_one (k : ℤ) :
    (3 * k + 1) * (3 * k + 2) / 2 = 3 * (3 * k * (k + 1) / 2) + 1 := by
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
  have h1 : 3 * k * (k + 1) = 2 * (3 * t) := by nlinarith [ht]
  have h2 : (3 * k + 1) * (3 * k + 2) = 2 * (9 * t + 1) := by nlinarith [ht]
  rw [h1, h2]
  omega

private lemma sign_three (k : ℤ) :
    (-1 : ℂ) ^ (3 * k) = (-1 : ℂ) ^ k := by
  rw [zpow_mul]
  norm_num

private lemma lane0 (q z : ℂ) (k : ℤ) :
    LTerm q z (3 * k) = rankTerm z (q ^ 3) k := by
  have hp (j : ℤ) : q ^ (3 * j) = (q ^ 3) ^ j := by
    rw [zpow_mul]
    rfl
  rw [lterm_zpow, rankTerm, tri_three, sign_three, hp, hp]

private lemma lane1 (q z : ℂ) (hq0 : q ≠ 0) (k : ℤ) :
    LTerm q z (3 * k + 1) = -q * sTerm (z * q) (q ^ 3) k := by
  rw [lterm_zpow, sTerm]
  rw [show (3 * k + 1) * (3 * k + 1 + 1) / 2 =
    3 * (3 * k * (k + 1) / 2) + 1 by
      rw [show 3 * k + 1 + 1 = 3 * k + 2 by ring]
      exact tri_three_one k]
  have hp (j : ℤ) : q ^ (3 * j + 1) = (q ^ 3) ^ j * q := by
    rw [zpow_add₀ hq0, zpow_mul, zpow_one]
    rfl
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), sign_three, zpow_one,
    hp, hp]
  ring

private lemma reflect (q z : ℂ) (h : Reg z q) (k : ℤ) :
    LTerm q z (-k) = -(1 / z) * LTerm q (1 / z) k := by
  have hqk : q ^ k ≠ 0 := zpow_ne_zero _ h.qNeZero
  have hzq : 1 - (1 / z) * q ^ k ≠ 0 := (regular_inverse h).poleFree k
  have he : (-k) * (-k + 1) / 2 + k = k * (k + 1) / 2 := by
    rw [show (-k) * (-k + 1) = k * (k + 1) - 2 * k by ring]
    omega
  have hsign : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
    rw [zpow_neg, ← inv_zpow]
    norm_num
  have hp : q ^ ((-k) * (-k + 1) / 2) * q ^ k =
      q ^ (k * (k + 1) / 2) := by
    rw [← zpow_add₀ h.qNeZero, he]
  have hdiff : q ^ k - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (orbit_of_regular h k))
  rw [lterm_zpow, lterm_zpow, hsign, zpow_neg q k,
    show 1 - z * (q ^ k)⁻¹ = (q ^ k - z) / q ^ k by
      field_simp [hqk] <;> ring, div_div_eq_mul_div, mul_assoc, hp]
  have hden : 1 - (1 / z) * q ^ k = -(q ^ k - z) / z := by
    field_simp [h.zNeZero] <;> ring
  rw [hden]
  field_simp [hdiff, h.zNeZero] <;> ring

private lemma dissection {z q : ℂ} (h : Reg z q) :
    LSeries q z = rankSeries z (q ^ 3) - q * S (z * q) (q ^ 3) +
      (q / z) * S ((1 / z) * q) (q ^ 3) := by
  have hs := Entry_12_2_2.term_summable q z h.qNorm h.qNeZero h.zNeZero
  unfold Entry_12_2_2.series
  rw [tsum_split_three _ hs]
  have h0 : (∑' k : ℤ, LTerm q z (3 * k)) = rankSeries z (q ^ 3) :=
    tsum_congr (lane0 q z)
  have h1 : (∑' k : ℤ, LTerm q z (3 * k + 1)) = -q * S (z * q) (q ^ 3) := by
    unfold S
    rw [← tsum_mul_left]
    exact tsum_congr (lane1 q z h.qNeZero)
  have h2 : (∑' k : ℤ, LTerm q z (3 * k + 2)) =
      (q / z) * S ((1 / z) * q) (q ^ 3) := by
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight (1 : ℤ))
    rw [← e.tsum_eq (fun k : ℤ => LTerm q z (3 * k + 2))]
    unfold S
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    have he : 3 * e k + 2 = -(3 * k + 1) := by
      change 3 * (-k - 1) + 2 = -(3 * k + 1)
      ring
    change LTerm q z (3 * e k + 2) = _
    rw [he, reflect q z h, lane1 q (1 / z) h.qNeZero]
    ring
  rw [h0, h1, h2]
  ring

/-- The cubic identity with a pole-free parameter z; the printed parameter
is obtained by substituting z=-a. -/
theorem cubic_identity (z q : ℂ) (h : Reg z q) :
    A z (q ^ 3) - q * B (z * q) (q ^ 3) +
      (q / z) * B ((1 / z) * q) (q ^ 3) =
        pinf q q ^ 2 / (pinf (q ^ 3) (q ^ 3) * pinf z q * pinf (q / z) q) := by
  have hQ := regular_cube h
  have hQ1 := regular_cube
    (RNotes.PartIII.Chapter03.Entry_3_2_1.regular_mul_q h)
  have hQ2 := regular_cube
    (RNotes.PartIII.Chapter03.Entry_3_2_1.regular_mul_q (regular_inverse h))
  have hd := dissection h
  rw [← A_rank hQ, shifted_rank_eval hQ1, shifted_rank_eval hQ2,
    reciprocal_theta h] at hd
  have hE := eulerPochhammerInfinity_ne_zero (q ^ 3) hQ.qNorm
  have hD1 := qPochhammerInfinity_ne_zero_of_finiteQPoch z q h.qNorm (finite_z h)
  have hD2 := qPochhammerInfinity_ne_zero_of_finiteQPoch (q / z) q h.qNorm (finite_Qz h)
  apply mul_left_cancel₀ hE
  calc
    _ = pinf (q ^ 3) (q ^ 3) * A z (q ^ 3) -
          q * (pinf (q ^ 3) (q ^ 3) * B (z * q) (q ^ 3)) +
          (q / z) * (pinf (q ^ 3) (q ^ 3) * B ((1 / z) * q) (q ^ 3)) := by ring
    _ = pinf q q ^ 2 / (pinf z q * pinf (q / z) q) := hd.symm
    _ = _ := by field_simp [hE, hD1, hD2] <;> ring

/-- Written with the literal Chapter 12 signs and the base q³. -/
theorem literal_cubic (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (horb : ∀ k : ℤ, a ≠ -(q ^ k)) :
    (∑' n : ℕ, q ^ (3 * n ^ 2) /
        (poch (-a) (q ^ 3) (n + 1) * poch (-(q ^ 3 / a)) (q ^ 3) n)) -
      (∑' n : ℕ, q ^ (3 * n ^ 2 + 3 * n + 1) /
        (poch (-(a * q)) (q ^ 3) (n + 1) * poch (-(q ^ 2 / a)) (q ^ 3) (n + 1))) -
      1 / a * (∑' n : ℕ, q ^ (3 * n ^ 2 + 3 * n + 1) /
        (poch (-(q / a)) (q ^ 3) (n + 1) * poch (-(a * q ^ 2)) (q ^ 3) (n + 1))) =
      pinf q q ^ 2 / (pinf (q ^ 3) (q ^ 3) * pinf (-a) q * pinf (-(q / a)) q) := by
  have hreg : Reg (-a) q := regular_of_orbit _ _ hq hq0 (neg_ne_zero.mpr ha) (by
    intro k hk
    exact horb k (by linear_combination -hk))
  have H := cubic_identity (-a) q hreg
  have hA : A (-a) (q ^ 3) =
      ∑' n : ℕ, q ^ (3 * n ^ 2) /
        (poch (-a) (q ^ 3) (n + 1) * poch (-(q ^ 3 / a)) (q ^ 3) n) := by
    unfold A aTerm
    apply tsum_congr
    intro n
    rw [← pow_mul, div_neg]
  have hB1 : q * B ((-a) * q) (q ^ 3) =
      ∑' n : ℕ, q ^ (3 * n ^ 2 + 3 * n + 1) /
        (poch (-(a * q)) (q ^ 3) (n + 1) * poch (-(q ^ 2 / a)) (q ^ 3) (n + 1)) := by
    unfold B bTerm
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have hpar : q ^ 3 / (-a * q) = -(q ^ 2 / a) := by
      field_simp [ha, hq0] <;> ring
    rw [hpar, neg_mul, ← pow_mul,
      show 3 * (n ^ 2 + n) = 3 * n ^ 2 + 3 * n by ring, pow_succ]
    ring
  have hB2 : q * B ((1 / (-a)) * q) (q ^ 3) =
      ∑' n : ℕ, q ^ (3 * n ^ 2 + 3 * n + 1) /
        (poch (-(q / a)) (q ^ 3) (n + 1) * poch (-(a * q ^ 2)) (q ^ 3) (n + 1)) := by
    unfold B bTerm
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have hp : (1 / (-a)) * q = -(q / a) := by ring
    have hd : q ^ 3 / (-(q / a)) = -(a * q ^ 2) := by
      field_simp [ha, hq0] <;> ring
    rw [hp, hd, ← pow_mul, show 3 * (n ^ 2 + n) = 3 * n ^ 2 + 3 * n by ring,
      pow_succ]
    ring
  rw [hA, hB1, show q / (-a) = -(1 / a) * q by ring, mul_assoc, hB2] at H
  rw [show -(1 / a) * q = -(q / a) by ring] at H
  linear_combination H

end

end RNotes.PartI.Chapter12.CubicPF


