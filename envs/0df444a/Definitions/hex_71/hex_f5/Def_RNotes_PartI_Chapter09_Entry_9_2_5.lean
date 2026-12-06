-- Prove2me | Definitions.hex_71.hex_f5.Def_RNotes_PartI_Chapter09_Entry_9_2_5
-- name    : RNotes_PartI_Chapter09_Entry_9_2_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:49:35.755378+00:00
-- url     : https://prove2.me/theorems/71f524c7-1662-5a29-8f40-44ad824c431a
-- title:
--   Lost Notebook formalization support module PartI.Chapter09.Entry_9_2_5
-- statement:
--   Support module `RNotes.PartI.Chapter09.Entry_9_2_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter09.Entry_9_2_5 of the rnote repository at 70aab5fc.

import Definitions.hex_d3.hex_ab.Def_RNotes_PartI_Chapter09_Entry_9_3_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 9.2.5

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed p. 226,
one-based PDF p. 232 (lost notebook p. 32).

Entry 9.2.5 (9.2.7):

    ∑_{n ≥ 0} (-1)^n a^n q^n / (aq;q^2)_{n+1}
      = ∑_{n ≥ 0} (-1)^n a^{2n} q^{2n^2+2n} / (a^2q^2;q^4)_{n+1}.

Hypotheses: `|q| < 1` (chapter convention) and `|aq| < 1`.  The latter is
the convergence condition of the left series (its terms are
`(-aq)^n/(aq;q^2)_{n+1}` and `(aq;q^2)_{n+1}` tends to a finite limit);
under it every printed denominator is automatically nonzero.

Numerical check (mpmath, three complex points with `|aq| < 1`,
one with `|aq| ≈ 0.86`, extended to enough terms): residuals `< 1e-15`
(limited only by truncation of the slowly converging point); the two fast
points give `< 1e-40`.  Verdict: TRUE.

Proof (as in the book): Rogers--Fine (9.1.1) with `q → q^2`, `α = 0`,
`β = aq^3`, `τ = -aq`, divided by `(1-aq)(1+aq)`, using
`(a^2q^2;q^4)_m = (aq;q^2)_m (-aq;q^2)_m`.
-/

namespace RNotes.PartI.Chapter09.Entry_9_2_5

open RNotes
open RNotes.PartII.Chapter01
open RNotes.PartI.Chapter09.Entry_9_3_3
open Filter
open scoped Topology

noncomputable section

noncomputable def literalLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ n * q ^ n / Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1)

noncomputable def literalRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (2 * n ^ 2 + 2 * n) /
    Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 4) (n + 1)

/-- Entry 9.2.5, equation (9.2.7), verbatim. -/
def literalStatement (a q : ℂ) : Prop :=
  ∑' n : ℕ, literalLeftTerm a q n = ∑' n : ℕ, literalRightTerm a q n

/-- `(x^2;Q^2)_n = (x;Q)_n (-x;Q)_n`. -/
theorem poch_sq (x Q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (x ^ 2) (Q ^ 2) n =
      Upstream.finiteQPoch x Q n * Upstream.finiteQPoch (-x) Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ,
        Upstream.finiteQPoch_succ, ih, ← pow_mul, mul_comm 2 n, pow_mul]
      ring

theorem affine_zero_specialization (a q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer (a * q ^ 3) (0 * (-(a * q)) * q ^ 2) (q ^ 2) n =
      (a * q ^ 3) ^ n := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Entry_1_6_1.affinePochhammer_succ, ih, pow_succ]
      ring

theorem exponent_identity (n : ℕ) :
    n + 3 * n + 2 * (n * (n - 1)) = 2 * n ^ 2 + 2 * n := by
  cases n with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; ring

theorem rightTerm_eq (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) (n : ℕ) :
    RogersFine.rightTerm 0 (a * q ^ 3) (q ^ 2) (-(a * q)) n =
      (1 - a * q) * (1 + a * q) * literalRightTerm a q n := by
  have h1 : (1 - a * q) ≠ 0 := by
    intro h; have : a * q = 1 := by linear_combination -h
    rw [this, norm_one] at haq; exact lt_irrefl _ haq
  have h2 : (1 + a * q) ≠ 0 := by
    intro h; have : a * q = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at haq; exact lt_irrefl _ haq
  have hq2 := norm_pow_lt_one q hq 2 (by norm_num)
  have haq3 : ‖a * q ^ 3‖ < 1 := by
    rw [show a * q ^ 3 = (a * q) * q ^ 2 by ring, norm_mul]
    calc ‖a * q‖ * ‖q ^ 2‖ ≤ ‖a * q‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact haq
  have hB : Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _ haq3 hq2 n
  have hE : Upstream.finiteQPoch (-(a * q ^ 3)) (q ^ 2) n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _ (by rw [norm_neg]; exact haq3) hq2 n
  have hden : Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 4) (n + 1) =
      (1 - a * q) * (1 + a * q) *
        (Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) n *
          Upstream.finiteQPoch (-(a * q ^ 3)) (q ^ 2) n) := by
    rw [show a ^ 2 * q ^ 2 = (a * q) ^ 2 by ring,
      show q ^ 4 = (q ^ 2) ^ 2 by ring, poch_sq, poch_succ_left, poch_succ_left]
    rw [show a * q * q ^ 2 = a * q ^ 3 by ring,
      show -(a * q) * q ^ 2 = -(a * q ^ 3) by ring]
    ring
  rw [RogersFine.rightTerm, RogersFine.coreTerm, RogersFine.coreNumerator,
    RogersFine.coreDenominator, RogersFine.homogeneousPochhammer,
    affine_zero_specialization, literalRightTerm, hden,
    Entry_1_3_2.finiteQPoch_zero_parameter,
    show -(a * q) * q ^ 2 = -(a * q ^ 3) by ring]
  have hexp : (a * q ^ 3) ^ n * (-(a * q)) ^ n * (q ^ 2) ^ (n * (n - 1)) =
      (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (2 * n ^ 2 + 2 * n) := by
    rw [← exponent_identity n, neg_pow, mul_pow, mul_pow, two_mul, pow_add,
      pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  rw [← hexp]
  field_simp
  ring

theorem leftTerm_eq (a q : ℂ) (n : ℕ) :
    literalLeftTerm a q n =
      RogersFine.leftTerm 0 (a * q ^ 3) (q ^ 2) (-(a * q)) n / (1 - a * q) := by
  rw [literalLeftTerm, RogersFine.leftTerm, poch_succ_left,
    show a * q * q ^ 2 = a * q ^ 3 by ring,
    Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ## Entry 9.2.5 -/

theorem identity (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    literalStatement a q := by
  have h1 : (1 - a * q) ≠ 0 := by
    intro h; have : a * q = 1 := by linear_combination -h
    rw [this, norm_one] at haq; exact lt_irrefl _ haq
  have h2 : (1 + a * q) ≠ 0 := by
    intro h; have : a * q = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at haq; exact lt_irrefl _ haq
  have hq2 := norm_pow_lt_one q hq 2 (by norm_num)
  have haq3 : ‖a * q ^ 3‖ < 1 := by
    rw [show a * q ^ 3 = (a * q) * q ^ 2 by ring, norm_mul]
    calc ‖a * q‖ * ‖q ^ 2‖ ≤ ‖a * q‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact haq
  have hb : RogersFine.DenominatorAdmissible (a * q ^ 3) (q ^ 2) := fun n =>
    finiteQPoch_ne_zero_of_norm_lt_one _ _ haq3 hq2 n
  have h := RogersFine.identity 0 (a * q ^ 3) (q ^ 2) (-(a * q))
    ⟨hq2, by rw [norm_neg]; exact haq⟩ hb
  rw [RogersFine.statement, RogersFine.leftSeries, RogersFine.rightSeries,
    tsum_congr (rightTerm_eq a q hq haq), tsum_mul_left] at h
  rw [literalStatement, tsum_congr (leftTerm_eq a q), tsum_div_const,
    div_eq_iff h1]
  apply mul_left_cancel₀ h2
  rw [sub_neg_eq_add] at h
  linear_combination h

end

end RNotes.PartI.Chapter09.Entry_9_2_5


