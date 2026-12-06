-- Prove2me | Definitions.hex_02.hex_d0.Def_RNotes_PartI_Chapter09_Entry_9_3_1
-- name    : RNotes_PartI_Chapter09_Entry_9_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:49:39.683506+00:00
-- url     : https://prove2.me/theorems/02d0a857-e12b-52af-abb2-51a8fa819293
-- title:
--   Lost Notebook formalization support module PartI.Chapter09.Entry_9_3_1
-- statement:
--   Support module `RNotes.PartI.Chapter09.Entry_9_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter09.Entry_9_3_1 of the rnote repository at 70aab5fc.

import Definitions.hex_d3.hex_ab.Def_RNotes_PartI_Chapter09_Entry_9_3_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 9.3.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed p. 227,
one-based PDF p. 233 (lost notebook p. 29).

Entry 9.3.1 (9.3.1):

    ∑_{n ≥ 0} (-aq;q^2)_n (-aq)^n / (-aq^2;q^2)_n = ∑_{n ≥ 0} (-a)^n q^{n(n+1)/2}.

Hypotheses: `|q| < 1` (chapter convention) and `|aq| < 1`.  The latter is
the convergence condition of the left series (its terms are `(-aq)^n` times a
ratio of finite products tending to a finite nonzero limit); under it every
printed denominator is automatically nonzero.

Numerical check (mpmath, complex points with `|aq| < 1`): residuals
`< 1e-40` at the fast points, and the truncation-limited slow point
(`|aq| ≈ 0.86`) is re-checked with more terms (see report).  Verdict: TRUE.

Proof (the book's first proof): Rogers--Fine (9.1.1) with `q → q^2`,
`α = τ = -aq`, `β = -aq^2` gives
`∑ a^{2n} q^{2n^2+n} (1 - a q^{2n+1})`, which is the even/odd regrouping of
`∑ (-a)^n q^{n(n+1)/2}`.
-/

namespace RNotes.PartI.Chapter09.Entry_9_3_1

open RNotes
open RNotes.PartII.Chapter01
open RNotes.PartI.Chapter09.Entry_9_3_3
open Filter
open scoped Topology

noncomputable section

noncomputable def literalLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q) (q ^ 2) n * (-a * q) ^ n /
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n

noncomputable def literalRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-a) ^ n * q ^ (n * (n + 1) / 2)

/-- Entry 9.3.1, equation (9.3.1), verbatim. -/
def literalStatement (a q : ℂ) : Prop :=
  ∑' n : ℕ, literalLeftTerm a q n = ∑' n : ℕ, literalRightTerm a q n

/-- The regrouped summand produced by Rogers--Fine. -/
noncomputable def pairedTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (2 * n) * q ^ (2 * n ^ 2 + n) * (1 - a * q ^ (2 * n + 1))

theorem affine_specialization (a q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer (-a * q ^ 2) (-a * q * (-a * q) * q ^ 2) (q ^ 2) n =
      (-a * q ^ 2) ^ n * Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Entry_1_6_1.affinePochhammer_succ, ih, Upstream.finiteQPoch_succ, pow_succ]
      ring

theorem exponent_identity (n : ℕ) :
    2 * n + n + 2 * (n * (n - 1)) = 2 * n ^ 2 + n := by
  cases n with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; ring

theorem rightTerm_eq (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) (n : ℕ) :
    RogersFine.rightTerm (-a * q) (-a * q ^ 2) (q ^ 2) (-a * q) n =
      (1 + a * q) * pairedTerm a q n := by
  have hq2 := norm_pow_lt_one q hq 2 (by norm_num)
  have hsmall (k : ℕ) : ‖-a * q ^ (k + 2)‖ < 1 := by
    rw [show -a * q ^ (k + 2) = -(a * q) * q ^ (k + 1) by ring, norm_mul, norm_neg]
    calc ‖a * q‖ * ‖q ^ (k + 1)‖ ≤ ‖a * q‖ * 1 := by
          gcongr; exact (norm_pow_lt_one q hq _ (by omega)).le
      _ < 1 := by rw [mul_one]; exact haq
  have hB : Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _ (hsmall 0) hq2 n
  have hE : Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _ (hsmall 1) hq2 n
  have hC := poch_shift_rel (-a * q) (q ^ 2) n
  rw [show -a * q * q ^ 2 = -a * q ^ 3 by ring] at hC
  rw [RogersFine.rightTerm, RogersFine.coreTerm, RogersFine.coreNumerator,
    RogersFine.coreDenominator, RogersFine.homogeneousPochhammer,
    affine_specialization, pairedTerm, show -a * q * q ^ 2 = -a * q ^ 3 by ring]
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hB hE)]
  have hexp : (-a * q ^ 2) ^ n * (-a * q) ^ n * (q ^ 2) ^ (n * (n - 1)) =
      a ^ (2 * n) * q ^ (2 * n ^ 2 + n) := by
    rw [← exponent_identity n, mul_pow, mul_pow, neg_pow a, pow_add, pow_add,
      ← pow_mul, ← pow_mul, two_mul n, pow_add a]
    have h1 : ((-1 : ℂ) ^ n) * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (a ^ n * a ^ n * q ^ (2 * n) * q ^ n *
      q ^ (2 * (n * (n - 1)))) * h1
  have hsplit : (1 - -a * q * (-a * q) * (q ^ 2) ^ (2 * n)) =
      (1 - -a * q * (q ^ 2) ^ n) * (1 - a * q ^ (2 * n + 1)) := by
    rw [pow_succ, pow_mul, ← pow_mul, mul_comm 2 n, pow_mul]; ring
  rw [hsplit, ← hexp]
  linear_combination
    ((-a * q ^ 2) ^ n * (-a * q) ^ n * (q ^ 2) ^ (n * (n - 1)) *
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n * (1 - a * q ^ (2 * n + 1))) * hC

theorem leftTerm_eq (a q : ℂ) (n : ℕ) :
    RogersFine.leftTerm (-a * q) (-a * q ^ 2) (q ^ 2) (-a * q) n =
      literalLeftTerm a q n := by
  rw [RogersFine.leftTerm, literalLeftTerm]
  ring

theorem literalRightTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (literalRightTerm a q) := by
  refine Entry_9_2_1.summable_of_mul_ratio_tendsto_zero
    (g := fun k => -a * q ^ (k + 1)) (fun k => ?_) ?_
  · rw [literalRightTerm, literalRightTerm, Entry_9_2_1.triangle_succ, pow_add,
      pow_succ (-a)]
    ring
  · simpa using (Entry_9_2_1.tendsto_pow_succ_zero q hq).const_mul (-a)

theorem pairedTerm_eq (a q : ℂ) (n : ℕ) :
    pairedTerm a q n =
      literalRightTerm a q (2 * n) + literalRightTerm a q (2 * n + 1) := by
  have he : 2 * n * (2 * n + 1) / 2 = 2 * n ^ 2 + n := by
    rw [show 2 * n * (2 * n + 1) = (2 * n ^ 2 + n) * 2 by ring,
      Nat.mul_div_cancel _ (by norm_num)]
  have ho : (2 * n + 1) * (2 * n + 1 + 1) / 2 = 2 * n ^ 2 + n + (2 * n + 1) := by
    rw [show (2 * n + 1) * (2 * n + 1 + 1) = (2 * n ^ 2 + n + (2 * n + 1)) * 2 by ring,
      Nat.mul_div_cancel _ (by norm_num)]
  rw [pairedTerm, literalRightTerm, literalRightTerm, he, ho, pow_add q,
    pow_succ (-a), pow_mul (-a), neg_sq, ← pow_mul]
  ring

/-! ## Entry 9.3.1 -/

theorem identity (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    literalStatement a q := by
  have h2 : (1 + a * q) ≠ 0 := by
    intro h; have : a * q = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at haq; exact lt_irrefl _ haq
  have hq2 := norm_pow_lt_one q hq 2 (by norm_num)
  have haq2 : ‖-a * q ^ 2‖ < 1 := by
    rw [show -a * q ^ 2 = -(a * q) * q by ring, norm_mul, norm_neg]
    calc ‖a * q‖ * ‖q‖ ≤ ‖a * q‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact haq
  have hb : RogersFine.DenominatorAdmissible (-a * q ^ 2) (q ^ 2) := fun n =>
    finiteQPoch_ne_zero_of_norm_lt_one _ _ haq2 hq2 n
  have h := RogersFine.identity (-a * q) (-a * q ^ 2) (q ^ 2) (-a * q)
    ⟨hq2, by rw [neg_mul, norm_neg]; exact haq⟩ hb
  rw [RogersFine.statement, RogersFine.leftSeries, RogersFine.rightSeries,
    tsum_congr (rightTerm_eq a q hq haq), tsum_mul_left,
    tsum_congr (leftTerm_eq a q)] at h
  have hpaired : ∑' n, pairedTerm a q n = ∑' n, literalRightTerm a q n := by
    have hs := literalRightTerm_summable a q hq
    have hev : Summable fun k => literalRightTerm a q (2 * k) :=
      hs.comp_injective (fun x y hxy => by simpa using hxy)
    have hod : Summable fun k => literalRightTerm a q (2 * k + 1) :=
      hs.comp_injective (fun x y hxy => by simpa using hxy)
    rw [tsum_congr (pairedTerm_eq a q), hev.tsum_add hod,
      tsum_even_add_odd hev hod]
  rw [literalStatement, ← hpaired]
  apply mul_left_cancel₀ h2
  rw [show (1 : ℂ) - -a * q = 1 + a * q by ring] at h
  exact h

end

end RNotes.PartI.Chapter09.Entry_9_3_1


