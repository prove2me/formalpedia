-- Prove2me | Definitions.hex_f5.hex_ae.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Rank245
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_Rank245
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:56:49.324004+00:00
-- url     : https://prove2.me/theorems/f5ae969a-ab94-5cbd-aa2e-fdea8ed45184
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_Rank245
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_Rank245` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 31 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_Rank245 of the rnote repository at 10f18208.

import Definitions.hex_a1.hex_ef.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Core
import Definitions.hex_f0.hex_6e.Def_RNotes_PartII_Chapter04_Entry_4_2_16_Continuity
import Definitions.hex_c9.hex_dc.Def_RNotes_PartII_Chapter04_Entry_4_2_16_Watson
import Definitions.hex_c9.hex_2c.Def_RNotes_PartII_Chapter04_Entry_4_2_16_WatsonLimit
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Definitions.hex_64.hex_8b.Def_RNotesQseries_Chapter04

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 2.1.2: Rank 2.4.5 bridge (Andrews-Berndt equation 2.4.5)

This file implements the bridge between the Watson transformation (Entry 4.2.16)
and the Appell/Lambert series used in the five-dissection proof.

The key theorem `rank_identity` proves Andrews-Berndt equation (2.4.5):
(q;q)_∞ * Σ_{n≥0} q^(n²)/((zq;q)_n(q/z;q)_n) = (1-z) * Σ_{n∈ℤ} (-1)^n q^(n(3n+1)/2)/(1-zq^n)

This is obtained by specializing Entry 4.2.16 at a=-z, b=-z⁻¹.

NOTE: This file cannot import Entry_2_1_2_Appell due to circular dependency.
We define local copies of Sigma-related definitions here.
-/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245

open RNotes
open RNotes.PartII.Chapter04
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open RNotes.PartII.Chapter04.Entry_4_2_16.Watson
open Filter Topology
open scoped BigOperators

/-! ## Definitions -/

/-- The term of the bilateral rank series.

rankTerm(z,Q,n) = (-1)^n * Q^(n(3n+1)/2) / (1-z*Q^n)
-/
noncomputable def rankTerm (z Q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * Q ^ (n * (3 * n + 1) / 2) /
    (1 - z * Q ^ n)

/-- The bilateral rank series.

rankSeries(z,Q) = Σ_{n∈ℤ} rankTerm(z,Q,n)
-/
noncomputable def rankSeries (z Q : ℂ) : ℂ :=
  ∑' n : ℤ, rankTerm z Q n

/-- The unilateral rank series (the left side of (2.4.5)).

rankUnilateral(z,Q) = Σ_{n≥0} Q^(n²) / ((zQ;Q)_n * (Q/z;Q)_n)
-/
noncomputable def rankUnilateral (z Q : ℂ) : ℂ :=
  ∑' n : ℕ,
    Q ^ (n ^ 2) /
      (Upstream.finiteQPoch (z * Q) Q n *
        Upstream.finiteQPoch (Q / z) Q n)

/-- The Euler pentagonal term.

eulerTerm(Q,n) = (-1)^n * Q^(n(3n+1)/2)
-/
noncomputable def eulerTerm (Q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * Q ^ (n * (3 * n + 1) / 2)

/-- The Euler pentagonal series.

eulerSeries(Q) = Σ_{n∈ℤ} eulerTerm(Q,n)
-/
noncomputable def eulerSeries (Q : ℂ) : ℂ :=
  ∑' n : ℤ, eulerTerm Q n

/-- The Sigma term (local copy for the bridge).

SigmaTerm(u,v,Q,n) = (-1)^n * v^n * Q^(3n(n+1)/2) / (1-u*Q^n)
-/
noncomputable def SigmaTerm (u v Q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * v ^ n * Q ^ (3 * n * (n + 1) / 2) /
    (1 - u * Q ^ n)

/-- The bilateral Appell/Lambert sum Sigma(u,v,Q) (local copy for the bridge).

Sigma(u,v,Q) = Σ_{n∈ℤ} SigmaTerm(u,v,Q,n)
-/
noncomputable def Sigma (u v Q : ℂ) : ℂ :=
  ∑' n : ℤ, SigmaTerm u v Q n

/-! ## Helper lemmas for exponent manipulation -/

/-- The source exponent cast to ℤ. -/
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

/-! ## Denominator nonvanishing conditions -/

/-- The denominator 1 - z * Q^n is nonzero for all n. -/
private theorem rankDen_ne_zero
    (z Q : ℂ)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hQz : ‖Q / z‖ < 1)
    (n : ℤ) :
    1 - z * Q ^ n ≠ 0 := by
  intro h
  have h1 : z * Q ^ n = 1 := by rw [sub_eq_zero] at h; exact h.symm
  have hQpos : (0:ℝ) < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hzpos : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
  have hnorm : ‖z‖ * ‖Q‖ ^ n = 1 := by
    have h2 := congrArg norm h1
    rw [norm_mul, norm_zpow] at h2
    simpa using h2
  have hlt : ‖Q‖ < ‖z‖ := by
    rw [norm_div, div_lt_one hzpos] at hQz; exact hQz
  have hcancel : ‖Q‖ * ‖Q‖⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hQpos)
  rcases Int.lt_or_le n 0 with hn | hn
  · have hle : ‖Q‖ ^ (-1 : ℤ) ≤ ‖Q‖ ^ n :=
      zpow_le_zpow_right_of_le_one₀ hQpos (le_of_lt hQ) (by omega)
    rw [zpow_neg_one] at hle
    nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt hzpos)]
  · have hle : ‖Q‖ ^ n ≤ 1 := by
      lift n to ℕ using hn
      rw [zpow_natCast]
      exact pow_le_one₀ (le_of_lt hQpos) (le_of_lt hQ)
    nlinarith

/-! ## Summability of rank and Euler series -/

/-- The rank series is absolutely summable. -/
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

/-! ## Relation between rank and Euler terms -/

/-- The exponent shift from rank to Sigma. -/
private theorem rank_to_sigma_exponent (n : ℤ) :
    n * (3 * n + 1) / 2 + n = 3 * n * (n + 1) / 2 := by
  ring_nf
  omega

/-- The difference between rank and Euler terms equals z times the Sigma term. -/
private theorem rankTerm_sub_eulerTerm
    (z Q : ℂ)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hQz : ‖Q / z‖ < 1)
    (n : ℤ) :
    rankTerm z Q n - eulerTerm Q n =
      z * SigmaTerm z 1 Q n := by
  have hden := rankDen_ne_zero z Q hz hz0 hQ hQ0 hQz n

  have hpow :
      Q ^ (n * (3 * n + 1) / 2) * Q ^ n =
        Q ^ (3 * n * (n + 1) / 2) := by
    rw [← zpow_add₀ hQ0, rank_to_sigma_exponent]

  unfold rankTerm eulerTerm SigmaTerm

  calc
    (-1 : ℂ) ^ n * Q ^ (n * (3 * n + 1) / 2) /
          (1 - z * Q ^ n) -
        (-1 : ℂ) ^ n * Q ^ (n * (3 * n + 1) / 2)
        =
      ((-1 : ℂ) ^ n * Q ^ (n * (3 * n + 1) / 2)) *
          (z * Q ^ n) / (1 - z * Q ^ n) := by
        field_simp [hden]
        ring
    _ =
      z * (((-1 : ℂ) ^ n *
          (Q ^ (n * (3 * n + 1) / 2) * Q ^ n)) /
            (1 - z * Q ^ n)) := by
        ring
    _ =
      z * (((-1 : ℂ) ^ n *
          Q ^ (3 * n * (n + 1) / 2)) /
            (1 - z * Q ^ n)) := by
        rw [hpow]
    _ =
      z * (((-1 : ℂ) ^ n * (1 : ℂ) ^ n *
          Q ^ (3 * n * (n + 1) / 2)) /
            (1 - z * Q ^ n)) := by
        simp only [one_zpow]
        <;> ring
    _ =
      z * SigmaTerm z 1 Q n := by
      rw [SigmaTerm, one_zpow, mul_one]


/-! ## Rank identity via the cleared Watson limit (Entry 4.2.16) -/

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

/-- `rank_identity` under minimal hypotheses: `z ≠ 1` and no pole `z Q^n = 1`.
Covers `|z| = 1` (roots of unity) as well as `|z| < 1`. -/
theorem rank_identity_gen
    (z Q : ℂ)
    (hz1' : z ≠ 1) (hz0 : z ≠ 0)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hzQ : ‖z * Q‖ < 1)
    (hQz : ‖Q / z‖ < 1)
    (hden : ∀ n : ℤ, 1 - z * Q ^ n ≠ 0) :
    qPochhammerInfinity Q Q * rankUnilateral z Q =
      (1 - z) * rankSeries z Q := by
  have H := Entry_4_2_16.clearedStatement_of_q_ne_zero (-z) (-1 / z) Q hQ hQ0
  unfold Entry_4_2_16.clearedStatement at H
  have hab : -z * (-1 / z) * Q = Q := by field_simp
  rw [hab] at H
  have ha : -(-z) * Q = z * Q := by ring
  have hb : -(-1 / z) * Q = Q / z := by field_simp
  have hA : ∀ n, Upstream.finiteQPoch (z * Q) Q n ≠ 0 :=
    fun n => finiteQPoch_ne_zero_of_norm_lt_one _ _ hzQ hQ n
  have hB : ∀ n, Upstream.finiteQPoch (Q / z) Q n ≠ 0 :=
    fun n => finiteQPoch_ne_zero_of_norm_lt_one _ _ hQz hQ n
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

theorem rank_identity
    (z Q : ℂ)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hzQ : ‖z * Q‖ < 1)
    (hQz : ‖Q / z‖ < 1) :
    qPochhammerInfinity Q Q * rankUnilateral z Q =
      (1 - z) * rankSeries z Q := by
  have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
  exact rank_identity_gen z Q hz1 hz0 hQ hQ0 hzQ hQz
    (rankDen_ne_zero z Q hz hz0 hQ hQ0 hQz)

/-- `rank_identity` on the unit circle, `z ≠ 1` (e.g. a primitive fifth root of unity). -/
theorem rank_identity_unit
    (z Q : ℂ)
    (hz : ‖z‖ = 1) (hz1 : z ≠ 1)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    qPochhammerInfinity Q Q * rankUnilateral z Q =
      (1 - z) * rankSeries z Q := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
  have hQpos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  refine rank_identity_gen z Q hz1 hz0 hQ hQ0 (by rw [norm_mul, hz, one_mul]; exact hQ)
    (by rw [norm_div, hz, div_one]; exact hQ) ?_
  intro n h
  have h1 : ‖z * Q ^ n‖ = 1 := by
    rw [show z * Q ^ n = 1 by linear_combination -h, norm_one]
  rw [norm_mul, hz, one_mul, norm_zpow] at h1
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have : 1 < ‖Q‖ ^ n := one_lt_zpow_of_neg₀ hQpos hQ hn
    linarith
  · subst hn; apply hz1; rw [zpow_zero, mul_one] at h; linear_combination -h
  · have : ‖Q‖ ^ n < 1 := zpow_lt_one₀ hQpos hQ hn
    linarith

/-! ## Relations between phi, psi and Sigma -/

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

/-- `-1 + rankUnilateral/(1-z) = z·Σ(z,1,Q)/(Q;Q)_∞`, from `rank_identity` and Euler. -/
private theorem rank_to_sigma
    (z Q : ℂ)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hzQ : ‖z * Q‖ < 1)
    (hQz : ‖Q / z‖ < 1) :
    -1 + rankUnilateral z Q / (1 - z) =
      z / qPochhammerInfinity Q Q * Sigma z 1 Q := by
  have hR := rank_identity z Q hz hz0 hQ hQ0 hzQ hQz
  have hE0 : qPochhammerInfinity Q Q ≠ 0 := by
    rw [qPochhammerInfinity_self_eq_euler]
    exact RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct_ne_zero Q hQ
  have hz1 : 1 - z ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    rw [this] at hz; norm_num at hz
  have hdiff : rankSeries z Q - eulerSeries Q = z * Sigma z 1 Q := by
    unfold rankSeries eulerSeries Sigma
    rw [← (rankTerm_summable z Q hz0 hQ hQ0).tsum_sub (eulerTerm_summable Q hQ),
      ← tsum_mul_left]
    exact tsum_congr (rankTerm_sub_eulerTerm z Q hz hz0 hQ hQ0 hQz)
  rw [eulerSeries_eq Q hQ] at hdiff
  have hU : rankUnilateral z Q = (1 - z) * rankSeries z Q / qPochhammerInfinity Q Q := by
    rw [← hR]; field_simp
  rw [hU]
  field_simp
  linear_combination hdiff


/-- phi(q) = q / (q^5;q^5)_∞ * Sigma(q, 1, q^5).

MASTER 2026-09-24: restated. The old form (q^25 base, Sigma(q^5,1,q^25)) was
this identity with q ↦ q^5 applied to the right side only, and is FALSE:
at q = 0.1 the old sides are 0.1111222 vs 0.1000010. The present form agrees
to < 1e-30 at q = 0.1, 0.3, -0.4, 0.2+0.3i (mpmath, 30 digits). -/
theorem phi_eq_sigma
    (q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    RNotes.PartIII.Chapter02.Entry_2_1_2.phi q =
      q / qPochhammerInfinity (q ^ 5) (q ^ 5) *
        Sigma q 1 (q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hzQ : ‖q * q ^ 5‖ < 1 := by
    rw [← pow_succ']; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hQz : ‖q ^ 5 / q‖ < 1 := by
    rw [show q ^ 5 / q = q ^ 4 by field_simp, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have h := rank_to_sigma q (q ^ 5) (by simpa using hq) hq0 hq5 (pow_ne_zero 5 hq0) hzQ hQz
  rw [← h]
  unfold RNotes.PartIII.Chapter02.Entry_2_1_2.phi rankUnilateral
  congr 1
  rw [← tsum_div_const]
  refine tsum_congr fun n => ?_
  rw [finiteQPoch_succ_shift q (q ^ 5) n,
    show q ^ 4 = q ^ 5 / q by field_simp, ← pow_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- psi_over_q(q) = q / (q^5;q^5)_∞ * Sigma(q^2, 1, q^5).

MASTER 2026-09-24: restated for the same q ↦ q^5 slip as `phi_eq_sigma`; the
old form is FALSE (difference 1.1e-3 at q = 0.1). The present form agrees to
< 1e-30 at the same four points. -/
theorem psi_eq_sigma
    (q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    RNotes.PartIII.Chapter02.Entry_2_1_2.psi_over_q q =
      q / qPochhammerInfinity (q ^ 5) (q ^ 5) *
        Sigma (q ^ 2) 1 (q ^ 5) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hzQ : ‖q ^ 2 * q ^ 5‖ < 1 := by
    rw [← pow_add, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hQz : ‖q ^ 5 / q ^ 2‖ < 1 := by
    rw [show q ^ 5 / q ^ 2 = q ^ 3 by field_simp, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have h := rank_to_sigma (q ^ 2) (q ^ 5) hq2 (pow_ne_zero 2 hq0) hq5 (pow_ne_zero 5 hq0)
    hzQ hQz
  have hsum : (∑' n : ℕ, q ^ (5 * (n : ℤ) ^ 2 - 1) /
      (Upstream.finiteQPoch (q ^ 2) (q ^ 5) (n + 1) * Upstream.finiteQPoch (q ^ 3) (q ^ 5) n)) =
      rankUnilateral (q ^ 2) (q ^ 5) / (1 - q ^ 2) / q := by
    unfold rankUnilateral
    rw [← tsum_div_const, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    rw [finiteQPoch_succ_shift (q ^ 2) (q ^ 5) n,
      show q ^ 3 = q ^ 5 / q ^ 2 by field_simp,
      zpow_sub₀ hq0, zpow_one, show (5 * (n : ℤ) ^ 2) = ((5 * n ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← pow_mul]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  unfold RNotes.PartIII.Chapter02.Entry_2_1_2.psi_over_q
  rw [hsum]
  have hq2' : q ^ 2 = q * q := by ring
  calc -1 / q + rankUnilateral (q ^ 2) (q ^ 5) / (1 - q ^ 2) / q
      = (-1 + rankUnilateral (q ^ 2) (q ^ 5) / (1 - q ^ 2)) / q := by ring
    _ = q / qPochhammerInfinity (q ^ 5) (q ^ 5) * Sigma (q ^ 2) 1 (q ^ 5) := by
      rw [h]; field_simp

end RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245


