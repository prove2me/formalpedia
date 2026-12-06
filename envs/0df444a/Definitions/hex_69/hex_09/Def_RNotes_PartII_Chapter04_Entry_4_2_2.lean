-- Prove2me | Definitions.hex_69.hex_09.Def_RNotes_PartII_Chapter04_Entry_4_2_2
-- name    : RNotes_PartII_Chapter04_Entry_4_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:19:23.079607+00:00
-- url     : https://prove2.me/theorems/6909d871-7f74-5a71-911d-e83b7083510b
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_2
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_2 of the rnote repository at 10f18208.

import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.2

The source obtains this identity by replacing `a` with `a*q` in the first
equality of Entry 4.2.1 and multiplying by `1-a*q`.  The regularized
coefficient from Entry 4.2.1 makes that derivation valid without excluding
the removable parameter `a*q=1`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_2

open RNotes

noncomputable section

namespace Entry421

abbrev leftTerm := Entry_4_2_1.leftTerm
abbrev leftSeries := Entry_4_2_1.leftSeries
abbrev middleTerm := Entry_4_2_1.middleTerm
abbrev middleSeries := Entry_4_2_1.middleSeries
abbrev regularizedAlphaCore := Entry_4_2_1.regularizedAlphaCore
abbrev sourceMiddleExponent := Entry_4_2_1.sourceMiddleExponent

end Entry421

/-- Ramanujan's exponent `n(5n+3)/2`, represented without division. -/
def sourceExponent (n : ℕ) : ℕ :=
  Entry421.sourceMiddleExponent n + 2 * n

theorem sourceExponent_eq_printed (n : ℕ) :
    sourceExponent n = n * (5 * n + 3) / 2 := by
  have heven : 2 ∣ n * (5 * n + 3) := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · rw [hk]
      exact ⟨k * (5 * (2 * k) + 3), by ring⟩
    · rw [hk]
      exact ⟨(2 * k + 1) * (5 * k + 4), by ring⟩
  have hprinted :
      2 * (n * (5 * n + 3) / 2) = n * (5 * n + 3) :=
    Nat.mul_div_cancel' heven
  have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  unfold sourceExponent Entry421.sourceMiddleExponent
    Entry_4_2_1.sourceMiddleExponent
  nlinarith

noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2 + n) / Upstream.finiteQPoch q q n

noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch (a * q) q n *
      (1 - a * q ^ (2 * n + 1)) * a ^ (2 * n) *
      q ^ sourceExponent n /
    Upstream.finiteQPoch q q n

noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

theorem leftTerm_eq_specialized (a q : ℂ) (n : ℕ) :
    leftTerm a q n = Entry421.leftTerm (a * q) q n := by
  unfold leftTerm Entry421.leftTerm Entry_4_2_1.leftTerm
  rw [mul_pow, pow_add]
  ring

theorem leftSeries_eq_specialized (a q : ℂ) :
    leftSeries a q = Entry421.leftSeries (a * q) q := by
  unfold leftSeries Entry421.leftSeries
  exact tsum_congr (leftTerm_eq_specialized a q)

/-- The first finite factor is absorbed without cancelling `1-a*q`. -/
theorem scaled_regularizedAlphaCore (a q : ℂ) (n : ℕ) :
    (1 - a * q) * Entry421.regularizedAlphaCore (a * q) q n =
      Upstream.finiteQPoch (a * q) q n *
        (1 - a * q ^ (2 * n + 1)) := by
  cases n with
  | zero => simp [Entry421.regularizedAlphaCore,
      Entry_4_2_1.regularizedAlphaCore]
  | succ n =>
      have hsplit := finiteQPoch_add (a * q) q 1 n
      have hfirst : Upstream.finiteQPoch (a * q) q 1 = 1 - a * q := by
        simp
      change
        (1 - a * q) *
            (Upstream.finiteQPoch ((a * q) * q) q n *
              (1 - (a * q) * q ^ (2 * (n + 1)))) =
          Upstream.finiteQPoch (a * q) q (n + 1) *
            (1 - a * q ^ (2 * (n + 1) + 1))
      rw [show n + 1 = 1 + n by omega, hsplit, hfirst]
      simp only [pow_one]
      have hparameter : (a * q) * q = a * q ^ 2 := by ring
      have hfactor :
          (a * q) * q ^ (2 * (1 + n)) =
            a * q ^ (2 * (1 + n) + 1) := by
        rw [pow_succ']
        ring
      rw [hparameter, hfactor]
      ring

theorem scaled_middleTerm_eq_rightTerm (a q : ℂ) (n : ℕ) :
    (1 - a * q) * Entry421.middleTerm (a * q) q n =
      rightTerm a q n := by
  unfold Entry421.middleTerm Entry_4_2_1.middleTerm rightTerm
  rw [mul_pow]
  have hpow :
      q ^ (2 * n) *
          q ^ (2 * n ^ 2 + Nat.choose n 2) =
        q ^ sourceExponent n := by
    rw [← pow_add]
    unfold sourceExponent Entry421.sourceMiddleExponent
      Entry_4_2_1.sourceMiddleExponent
    congr 1
    omega
  calc
    (1 - a * q) *
          ((-1 : ℂ) ^ n * Entry421.regularizedAlphaCore (a * q) q n *
              (a ^ (2 * n) * q ^ (2 * n)) *
              q ^ (2 * n ^ 2 + Nat.choose n 2) /
            Upstream.finiteQPoch q q n) =
        (-1 : ℂ) ^ n *
            ((1 - a * q) * Entry421.regularizedAlphaCore (a * q) q n) *
            a ^ (2 * n) *
            (q ^ (2 * n) * q ^ (2 * n ^ 2 + Nat.choose n 2)) /
          Upstream.finiteQPoch q q n := by ring
    _ = (-1 : ℂ) ^ n * Upstream.finiteQPoch (a * q) q n *
          (1 - a * q ^ (2 * n + 1)) * a ^ (2 * n) *
          q ^ sourceExponent n /
        Upstream.finiteQPoch q q n := by
      rw [scaled_regularizedAlphaCore, hpow]
      ring

theorem rightSeries_eq_scaled_specialization (a q : ℂ) :
    rightSeries a q =
      (1 - a * q) * Entry421.middleSeries (a * q) q := by
  unfold rightSeries Entry421.middleSeries Entry_4_2_1.middleSeries
  rw [← tsum_mul_left]
  exact tsum_congr fun n => (scaled_middleTerm_eq_rightTerm a q n).symm

theorem leftTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (leftTerm a q) := by
  apply (Entry_4_2_1.leftTerm_summable (a * q) q hq).congr
  intro n
  exact (leftTerm_eq_specialized a q n).symm

theorem rightTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (rightTerm a q) := by
  apply ((Entry_4_2_1.middleTerm_summable (a * q) q hq).mul_left
    (1 - a * q)).congr
  intro n
  exact scaled_middleTerm_eq_rightTerm a q n

theorem infinity_first_factor (a q : ℂ) (hq : ‖q‖ < 1) :
    (1 - a * q) * qPochhammerInfinity ((a * q) * q) q =
      qPochhammerInfinity (a * q) q := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) q hq 1
  simpa using hsplit.symm

noncomputable def statement (a q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) q * leftSeries a q = rightSeries a q

/-- This is the source's substitution-and-multiplication step before its
finite products and exponents are normalized. -/
noncomputable def sourceSpecializationStatement (a q : ℂ) : Prop :=
  (1 - a * q) *
      (qPochhammerInfinity ((a * q) * q) q *
        Entry421.leftSeries (a * q) q) =
    (1 - a * q) * Entry421.middleSeries (a * q) q

theorem sourceSpecialization (a q : ℂ) (hq : ‖q‖ < 1) :
    sourceSpecializationStatement a q := by
  unfold sourceSpecializationStatement
  rw [Entry_4_2_1.first_identity (a * q) q hq]

/-- Entry 4.2.2 on its full printed parameter domain. -/
theorem identity (a q : ℂ) (hq : ‖q‖ < 1) : statement a q := by
  have hsource := sourceSpecialization a q hq
  unfold sourceSpecializationStatement at hsource
  unfold statement
  rw [leftSeries_eq_specialized, rightSeries_eq_scaled_specialization]
  calc
    qPochhammerInfinity (a * q) q * Entry421.leftSeries (a * q) q =
        ((1 - a * q) * qPochhammerInfinity ((a * q) * q) q) *
          Entry421.leftSeries (a * q) q := by
      rw [infinity_first_factor a q hq]
    _ = (1 - a * q) *
        (qPochhammerInfinity ((a * q) * q) q *
          Entry421.leftSeries (a * q) q) := by ring
    _ = (1 - a * q) * Entry421.middleSeries (a * q) q := hsource

end

end RNotes.PartII.Chapter04.Entry_4_2_2


