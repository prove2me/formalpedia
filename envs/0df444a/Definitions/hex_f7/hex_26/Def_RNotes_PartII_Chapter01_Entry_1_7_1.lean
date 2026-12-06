-- Prove2me | Definitions.hex_f7.hex_26.Def_RNotes_PartII_Chapter01_Entry_1_7_1
-- name    : RNotes_PartII_Chapter01_Entry_1_7_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:14:57.30556+00:00
-- url     : https://prove2.me/theorems/f7261d8a-a9ba-5ca8-84e1-a5eccd383c48
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_1
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 97 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_1 of the rnote repository at 163a232e.

import Definitions.hex_08.hex_44.Def_RNotes_PartII_Chapter01_Entry_1_6_7
import Definitions.hex_de.hex_2b.Def_RNotes_PartII_Chapter01_ParityHeine
import Definitions.hex_d9.hex_47.Def_RNotes_PartII_Chapter01_Entry_1_4_16

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.1

Entry 1.7.1, printed pages 28--29 and notebook page 5, states for every
complex `a`

    sum n>=0 (-a;q)_(2n+1) q^(2n+1)/(q;q^2)_(n+1)
      + sum n>=0 (-a)^n q^(n(n+1)/2)
      = (-a*q;q)_infinity/(q;q^2)_infinity
          * sum n>=0 (-a)^n q^(n(n+1)/2)/(-a*q;q)_n.

The assertion that `a` is arbitrary is incompatible with the quotient on
the right: for example, `q=1/2` and `a=-2` make its `n=1` denominator zero.
We therefore cancel each finite denominator against `(-a*q;q)_infinity`
and use the resulting entire continuation as the primary theorem.

The source combines two specializations of Heine's transformation and then
uses Entry 1.6.4.  The proof below keeps that mathematical architecture but
removes both limiting arguments.  Equation (1.7.6) is proved by an explicit
Euler/q-binomial double series.  A second explicit double series proves the
specialized Heine step in (1.7.7), after which the already formalized
elementary coefficient proof of Entry 1.6.4 applies.  Normal convergence and
the complex identity theorem remove the temporary local bound on `a`.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_1

open RNotes
open Filter
open scoped BigOperators Topology

/-! ## Source statement and its removable continuation -/

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

def localDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧ ‖a * q‖ < 1

/-- Regularity omitted from the printed assertion that `a` is arbitrary. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-a * q) q n ≠ 0

noncomputable def firstLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-a) q (2 * n + 1) * q ^ (2 * n + 1) /
    RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1)

noncomputable def firstLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstLeftTerm a q n

noncomputable def secondLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-a) ^ n * q ^ RNotesQseries.triangular n

noncomputable def secondLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondLeftTerm a q n

noncomputable def literalRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-a) ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (-a * q) q n

noncomputable def literalRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a q n

noncomputable def literalStatement (a q : ℂ) : Prop :=
  firstLeftSeries a q + secondLeftSeries a q =
    qPochhammerInfinity (-a * q) q /
        qPochhammerInfinity q (q ^ 2) * literalRightSeries a q

/-- Cancelling the finite right denominator leaves the product tail which
starts immediately after its last factor. -/
noncomputable def continuedRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-a) ^ n * q ^ RNotesQseries.triangular n *
    qPochhammerInfinity ((-a * q) * q ^ n) q

noncomputable def continuedRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedRightTerm a q n

/-- The denominator-free continuation of the printed identity. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  qPochhammerInfinity q (q ^ 2) *
      (firstLeftSeries a q + secondLeftSeries a q) =
    continuedRightSeries a q

/-- The printed domain contains a zero denominator already at `n=1`. -/
theorem printedDomain_not_denominatorAdmissible :
    ∃ a q : ℂ, chapterDomain q ∧ ¬ DenominatorAdmissible a q := by
  refine ⟨-2, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h 1
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## A direct double-series proof of equation (1.7.6) -/

/-- The auxiliary quotient series common to (1.7.5) and (1.7.6). -/
noncomputable def besselTerm (a q : ℂ) (n : ℕ) : ℂ :=
  q ^ n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (a * q) q n)

noncomputable def besselSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, besselTerm a q n

/-- After multiplication by `(a*q;q)_infinity`, the potentially singular
finite denominator has become a shifted product tail. -/
noncomputable def besselContinuedTerm (a q : ℂ) (n : ℕ) : ℂ :=
  qBinomialTerm 0 q q n *
    qPochhammerInfinity ((a * q) * q ^ n) q

noncomputable def besselContinuedSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, besselContinuedTerm a q n

/-- The `b -> 0` Heine kernel.  Rows are Euler products; columns are the
q-binomial theorem. -/
noncomputable def besselDoubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm 0 q q n *
    Entry_1_4_6.eulerParameterTerm q (-a) m * q ^ (n * m)

theorem besselDoubleTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (besselDoubleTerm a q)) := by
  have hbinomial := qBinomialSeries_summable 0 q q hq hq
  have heuler := Entry_1_4_8.eulerParameterSeries_summable q (-a) hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖qBinomialTerm 0 q q p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm q (-a) p.2‖) :=
    hbinomial.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  simp only [Function.uncurry_apply_pair, besselDoubleTerm, norm_mul,
    norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (qBinomialTerm 0 q q n))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q (-a) m))))

theorem besselDoubleTerm_eq_row (a q : ℂ) (n m : ℕ) :
    besselDoubleTerm a q n m =
      qBinomialTerm 0 q q n *
        Entry_1_4_6.eulerParameterTerm q ((-a) * q ^ n) m := by
  unfold besselDoubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

theorem besselRow_eq (a q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    (∑' m : ℕ, besselDoubleTerm a q n m) =
      besselContinuedTerm a q n := by
  calc
    (∑' m : ℕ, besselDoubleTerm a q n m) =
        ∑' m : ℕ, qBinomialTerm 0 q q n *
          Entry_1_4_6.eulerParameterTerm q ((-a) * q ^ n) m :=
      tsum_congr (besselDoubleTerm_eq_row a q n)
    _ = qBinomialTerm 0 q q n *
          Entry_1_4_6.eulerParameterSeries q ((-a) * q ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = besselContinuedTerm a q n := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q ((-a) * q ^ n) hq]
      unfold besselContinuedTerm
      congr 2
      ring

theorem besselContinuedSeries_eq_doubleSeries (a q : ℂ)
    (hq : chapterDomain q) :
    besselContinuedSeries a q =
      ∑' p : ℕ × ℕ, besselDoubleTerm a q p.1 p.2 := by
  have hdouble := besselDoubleTerm_summable a q hq
  have hiter : HasSum
      (fun n : ℕ => ∑' m : ℕ, besselDoubleTerm a q n m)
      (∑' p : ℕ × ℕ, besselDoubleTerm a q p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun n =>
      (hdouble.prod_factor n).hasSum
  rw [besselContinuedSeries]
  calc
    (∑' n : ℕ, besselContinuedTerm a q n) =
        ∑' n : ℕ, ∑' m : ℕ, besselDoubleTerm a q n m := by
      exact tsum_congr fun n => (besselRow_eq a q n hq).symm
    _ = ∑' p : ℕ × ℕ, besselDoubleTerm a q p.1 p.2 := hiter.tsum_eq

theorem besselDoubleTerm_eq_column (a q : ℂ) (n m : ℕ) :
    besselDoubleTerm a q n m =
      Entry_1_4_6.eulerParameterTerm q (-a) m *
        qBinomialTerm 0 q (q * q ^ m) n := by
  unfold besselDoubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Multiplication by `(q;q)_infinity` evaluates a column and cancels its
finite Euler denominator, leaving the `m`th term of the second source sum. -/
theorem product_mul_besselColumn (a q : ℂ) (m : ℕ)
    (hq : chapterDomain q) :
    qPochhammerInfinity q q *
        (∑' n : ℕ, besselDoubleTerm a q n m) =
      secondLeftTerm a q m := by
  have harg : ‖q * q ^ m‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hpow : ‖q‖ ^ m ≤ 1 :=
      pow_le_one₀ (norm_nonneg q) hq.le
    calc
      ‖q‖ * ‖q‖ ^ m ≤ ‖q‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg q)
      _ = ‖q‖ := by ring
      _ < 1 := hq
  have hseries := qBinomialTheorem_crossMultiplied
    0 q (q * q ^ m) hq harg
  have hzero : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  simp only [zero_mul] at hseries
  rw [hzero] at hseries
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq m
  have hden := finiteEulerPochhammer_ne_zero q hq m
  calc
    qPochhammerInfinity q q *
          (∑' n : ℕ, besselDoubleTerm a q n m) =
        qPochhammerInfinity q q *
          (Entry_1_4_6.eulerParameterTerm q (-a) m *
            qBinomialSeries 0 q (q * q ^ m)) := by
      congr 1
      rw [qBinomialSeries, ← tsum_mul_left]
      exact tsum_congr fun n => besselDoubleTerm_eq_column a q n m
    _ = secondLeftTerm a q m := by
      rw [hsplit]
      unfold Entry_1_4_6.eulerParameterTerm secondLeftTerm
      rw [show q * q ^ m = q * q ^ m by rfl]
      field_simp [hden]
      linear_combination
        ((-a) ^ m * q ^ RNotesQseries.triangular m) * hseries

/-- Equation (1.7.6), with its common finite denominator already cancelled.
This is the first elementary certificate replacing a singular Heine limit. -/
theorem equation_1_7_6_continued (a q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q q * besselContinuedSeries a q =
      secondLeftSeries a q := by
  have hdouble := besselDoubleTerm_summable a q hq
  rw [besselContinuedSeries_eq_doubleSeries a q hq, secondLeftSeries]
  calc
    qPochhammerInfinity q q *
          (∑' p : ℕ × ℕ, besselDoubleTerm a q p.1 p.2) =
        qPochhammerInfinity q q *
          (∑' m : ℕ, ∑' n : ℕ, besselDoubleTerm a q n m) := by
      congr 1
      rw [hdouble.tsum_comm]
      exact (hdouble.hasSum.prod_fiberwise fun n =>
        (hdouble.prod_factor n).hasSum).tsum_eq.symm
    _ = ∑' m : ℕ, qPochhammerInfinity q q *
          (∑' n : ℕ, besselDoubleTerm a q n m) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ, secondLeftTerm a q m := by
      exact tsum_congr fun m => product_mul_besselColumn a q m hq

/-! ## The parity-Heine specialization in equation (1.7.5) -/

/-- The even series produced by the parity split. -/
noncomputable def evenTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-a) q (2 * n) * q ^ (2 * n) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

noncomputable def evenSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, evenTerm a q n

theorem local_denominatorAdmissible (a q : ℂ)
    (hlocal : localDomain a q) :
    ParityHeine.DenominatorAdmissible (a * q) q := by
  intro n
  exact Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (a * q) q hlocal.2 hlocal.1 n

theorem zero_denominatorAdmissible (Q : ℂ) :
    ParityHeine.DenominatorAdmissible 0 Q := by
  intro n
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]

/-- On the local regular disk, multiplication by `(a*q;q)_infinity`
turns the auxiliary quotient series into its shifted-tail continuation. -/
theorem product_mul_besselSeries (a q : ℂ) (hlocal : localDomain a q) :
    qPochhammerInfinity (a * q) q * besselSeries a q =
      besselContinuedSeries a q := by
  rw [besselSeries, besselContinuedSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) q hlocal.1 n
  have hqden := finiteEulerPochhammer_ne_zero q hlocal.1 n
  have hadden := local_denominatorAdmissible a q hlocal n
  rw [hsplit]
  unfold besselTerm besselContinuedTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  field_simp [hqden, hadden]

/-- The specialized left side of Theorem 1.2.2 is the auxiliary quotient
series in (1.7.5). -/
theorem parityLeftTerm_eq_besselTerm (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    ParityHeine.leftTerm 0 (-q) (a * q) q q n =
      besselTerm a q n := by
  have hqden := finiteEulerPochhammer_ne_zero q hq n
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hq2den := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hneg := Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq n
  have hsign := Entry_1_5_3.finiteSignPair_split q n
  unfold ParityHeine.leftTerm besselTerm
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  rw [hsign]
  field_simp [hqden, hq2den, hneg]

theorem parityLeftSeries_eq_besselSeries (a q : ℂ)
    (hq : chapterDomain q) :
    ParityHeine.leftSeries 0 (-q) (a * q) q q =
      besselSeries a q := by
  rw [ParityHeine.leftSeries, besselSeries]
  exact tsum_congr fun n => parityLeftTerm_eq_besselTerm a q n hq

/-- The even branch of the parity transformation is the even series in
(1.7.5). -/
theorem parityEvenTerm_eq_evenTerm (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ParityHeine.evenTerm 0 (-q) (a * q) q q n = evenTerm a q n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hodd := finiteQPoch_ne_zero_of_factors q (q ^ 2) (fun k => by
    rw [qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro heq
    have hnorm : ‖q‖ * ‖q‖ ^ (2 * k) = 1 := by
      have hpower : q ^ (2 * k) = (q ^ 2) ^ k := by rw [← pow_mul]
      rw [← norm_pow, ← norm_mul, hpower, ← heq]
      simp
    have hlt : ‖q‖ * ‖q‖ ^ (2 * k) < 1 := by
      have hp : ‖q‖ ^ (2 * k) ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      calc
        ‖q‖ * ‖q‖ ^ (2 * k) ≤ ‖q‖ * 1 :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg q)
        _ = ‖q‖ := by ring
        _ < 1 := hq
    exact (ne_of_lt hlt) hnorm) n
  have heven := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hsplit := Entry_1_4_2.finite_euler_even_odd q n
  have hratio : (a * q) / (-q) = -a := by field_simp
  unfold ParityHeine.evenTerm evenTerm
  rw [hratio]
  simp only [zero_mul]
  rw [Entry_1_3_2.finiteQPoch_zero_parameter, hsplit]
  field_simp [hodd, heven]
  rw [(by simp : Even (2 * n)).neg_pow]

/-- The odd branch carries the minus sign in (1.7.5). -/
theorem parityOddTerm_eq_neg_firstLeftTerm (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ParityHeine.oddTerm 0 (-q) (a * q) q q n =
      -firstLeftTerm a q n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have heven := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hodd := finiteQPoch_ne_zero_of_factors q (q ^ 2) (fun k => by
    rw [qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro heq
    have hnorm : ‖q‖ * ‖q‖ ^ (2 * k) = 1 := by
      have hpower : q ^ (2 * k) = (q ^ 2) ^ k := by rw [← pow_mul]
      rw [← norm_pow, ← norm_mul, hpower, ← heq]
      simp
    have hpow : ‖q‖ ^ (2 * k) ≤ 1 :=
      pow_le_one₀ (norm_nonneg q) hq.le
    have hlt : ‖q‖ * ‖q‖ ^ (2 * k) < 1 := by
      calc
        ‖q‖ * ‖q‖ ^ (2 * k) ≤ ‖q‖ * 1 :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg q)
        _ = ‖q‖ := by ring
        _ < 1 := hq
    exact (ne_of_lt hlt) hnorm) (n + 1)
  have hEuler := Entry_1_4_6.finiteEuler_odd_split q n
  have hoddSplit0 := finiteQPoch_add q (q ^ 2) 1 n
  have hoddSplit :
      RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1) =
        (1 - q) * RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
    rw [show 1 + n = n + 1 by omega, pow_one,
      show q * q ^ 2 = q ^ 3 by ring] at hoddSplit0
    simpa [RNotes.Upstream.finiteQPoch_succ] using hoddSplit0
  have hratio : (a * q) / (-q) = -a := by field_simp
  unfold ParityHeine.oddTerm firstLeftTerm
  rw [hratio]
  simp only [zero_mul]
  rw [Entry_1_3_2.finiteQPoch_zero_parameter, hEuler]
  rw [show q * q = q ^ 2 by ring, hoddSplit]
  field_simp [heven, hodd]
  rw [(by simp : Odd (2 * n + 1)).neg_pow]
  ring

theorem parityEvenSeries_eq_evenSeries (a q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ParityHeine.evenSeries 0 (-q) (a * q) q q = evenSeries a q := by
  rw [ParityHeine.evenSeries, evenSeries]
  exact tsum_congr fun n => parityEvenTerm_eq_evenTerm a q n hq hq0

theorem parityOddSeries_eq_neg_firstLeftSeries (a q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ParityHeine.oddSeries 0 (-q) (a * q) q q =
      -firstLeftSeries a q := by
  rw [ParityHeine.oddSeries, firstLeftSeries, ← tsum_neg]
  exact tsum_congr fun n => parityOddTerm_eq_neg_firstLeftTerm a q n hq hq0

/-- Combining (1.7.5) with the elementary double-series proof of (1.7.6)
gives the first half of Entry 1.7.1 on the local disk. -/
theorem parity_combined_local (a q : ℂ) (hlocal : localDomain a q)
    (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q ^ 2) *
        (firstLeftSeries a q + secondLeftSeries a q) =
      qPochhammerInfinity (q ^ 2) (q ^ 2) * evenSeries a q := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hlocal.1
  have ht : ‖q‖ < 1 := hlocal.1
  have hb : ‖-q‖ < 1 := by first | exact hlocal.1 | (have hsimpa_aux := hlocal.1; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hlocal.1; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hlocal.1) | simpa [chapterDomain] using hlocal.1
  have hb0 : -q ≠ 0 := neg_ne_zero.mpr hq0
  have htrans := ParityHeine.transformation_crossMultiplied
    0 (-q) (a * q) q q hlocal.1 hb hb0 ht
    (local_denominatorAdmissible a q hlocal)
    (by simpa using zero_denominatorAdmissible (q ^ 2))
    (by simpa using zero_denominatorAdmissible (q ^ 2))
  rw [parityLeftSeries_eq_besselSeries a q hlocal.1,
    parityEvenSeries_eq_evenSeries a q hlocal.1 hq0,
    parityOddSeries_eq_neg_firstLeftSeries a q hlocal.1 hq0] at htrans
  simp only [zero_mul] at htrans
  have hzero : qPochhammerInfinity 0 (q ^ 2) = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzero, one_mul] at htrans
  rw [show q * q = q ^ 2 by ring] at htrans
  have hsplit := qPochhammerInfinity_even_odd q q hlocal.1
  have hsplit' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [pow_two] using hsplit
  have hbessel := product_mul_besselSeries a q hlocal
  have h176 := equation_1_7_6_continued a q hlocal.1
  have hrecip := Entry_1_5_3.reciprocalProduct q hlocal.1
  have hmiddle :
      secondLeftSeries a q =
        qPochhammerInfinity (-q) q *
          (qPochhammerInfinity (q ^ 2) (q ^ 2) * evenSeries a q -
            qPochhammerInfinity q (q ^ 2) * firstLeftSeries a q) := by
    calc
      secondLeftSeries a q =
          qPochhammerInfinity q q * besselContinuedSeries a q := h176.symm
      _ = qPochhammerInfinity q q *
          (qPochhammerInfinity (a * q) q * besselSeries a q) := by
        rw [hbessel]
      _ = qPochhammerInfinity (a * q) q *
          qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) * besselSeries a q := by
        rw [hsplit']
        ring
      _ = qPochhammerInfinity (-q) q *
          (qPochhammerInfinity (q ^ 2) (q ^ 2) * evenSeries a q -
            qPochhammerInfinity q (q ^ 2) * firstLeftSeries a q) := by
        first | exact htrans | (have hsimpa_aux := htrans; simp [mul_assoc] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := htrans; simp [mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_assoc; simpa [mul_assoc] using htrans) | simpa [mul_assoc] using htrans
  calc
    qPochhammerInfinity q (q ^ 2) *
          (firstLeftSeries a q + secondLeftSeries a q) =
        qPochhammerInfinity q (q ^ 2) * firstLeftSeries a q +
          qPochhammerInfinity q (q ^ 2) *
            (qPochhammerInfinity (-q) q *
              (qPochhammerInfinity (q ^ 2) (q ^ 2) * evenSeries a q -
                qPochhammerInfinity q (q ^ 2) * firstLeftSeries a q)) := by
      rw [hmiddle]
      ring
    _ = qPochhammerInfinity q (q ^ 2) * firstLeftSeries a q +
          (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (-q) q) *
            (qPochhammerInfinity (q ^ 2) (q ^ 2) * evenSeries a q -
              qPochhammerInfinity q (q ^ 2) * firstLeftSeries a q) := by ring
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) * evenSeries a q := by
      rw [show qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) q = 1 by
        simpa [mul_comm] using hrecip]
      ring

/-! ## A second elementary Heine kernel for equation (1.7.7) -/

/-- The common kernel for the base-`q^2` Heine specialization in (1.7.7).
Rows recover `evenSeries`; columns recover the left side of Entry 1.6.4. -/
noncomputable def evenDoubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm (-a) (q ^ 2) (q ^ 2) n *
    qBinomialTerm 0 (q ^ 2) (-a * q) m *
      (q ^ 2) ^ (n * m)

theorem evenDoubleTerm_summable (a q : ℂ) (hlocal : localDomain a q) :
    Summable (Function.uncurry (evenDoubleTerm a q)) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hlocal.1
  have hfirst := qBinomialSeries_summable
    (-a) (q ^ 2) (q ^ 2) hq2 hq2
  have hsecond := qBinomialSeries_summable
    0 (q ^ 2) (-a * q) hq2 (by simpa using hlocal.2)
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖qBinomialTerm (-a) (q ^ 2) (q ^ 2) p.1‖ *
        ‖qBinomialTerm 0 (q ^ 2) (-a * q) p.2‖) :=
    hfirst.norm.mul_of_nonneg hsecond.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  simp only [Function.uncurry_apply_pair, evenDoubleTerm, norm_mul,
    norm_pow]
  convert
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (qBinomialTerm (-a) (q ^ 2) (q ^ 2) n))
        (norm_nonneg (qBinomialTerm 0 (q ^ 2) (-a * q) m)))) using 1 <;> (try rfl)
      <;> simp only [mul_one, norm_pow]

theorem evenDoubleTerm_eq_row (a q : ℂ) (n m : ℕ) :
    evenDoubleTerm a q n m =
      qBinomialTerm (-a) (q ^ 2) (q ^ 2) n *
        qBinomialTerm 0 (q ^ 2)
          ((-a * q) * (q ^ 2) ^ n) m := by
  unfold evenDoubleTerm qBinomialTerm
  simp only [mul_pow, pow_mul]
  ring

/-- The base-`q^2` q-binomial theorem evaluates one row after multiplication
by the global product `(-a*q;q^2)_infinity`. -/
theorem product_mul_evenRow (a q : ℂ) (n : ℕ)
    (hlocal : localDomain a q) :
    qPochhammerInfinity (-a * q) (q ^ 2) *
        (∑' m : ℕ, evenDoubleTerm a q n m) = evenTerm a q n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hlocal.1
  have harg : ‖(-a * q) * (q ^ 2) ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hp : ‖q ^ 2‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
    calc
      ‖-a * q‖ * ‖q ^ 2‖ ^ n ≤ ‖-a * q‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg (-a * q))
      _ = ‖a * q‖ := by simp
      _ < 1 := hlocal.2
  have hseries := qBinomialTheorem_crossMultiplied 0 (q ^ 2)
    ((-a * q) * (q ^ 2) ^ n) hq2 harg
  have hzero : qPochhammerInfinity 0 (q ^ 2) = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  simp only [zero_mul] at hseries
  rw [hzero] at hseries
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q) (q ^ 2) hq2 n
  have hqden := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hBden := Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-a * q) (q ^ 2) (by simpa using hlocal.2) hq2 n
  have hparity := Entry_1_4_6.finitePoch_even_odd (-a) q n
  calc
    qPochhammerInfinity (-a * q) (q ^ 2) *
          (∑' m : ℕ, evenDoubleTerm a q n m) =
        qPochhammerInfinity (-a * q) (q ^ 2) *
          (qBinomialTerm (-a) (q ^ 2) (q ^ 2) n *
            qBinomialSeries 0 (q ^ 2)
              ((-a * q) * (q ^ 2) ^ n)) := by
      congr 1
      rw [qBinomialSeries, ← tsum_mul_left]
      exact tsum_congr fun m => evenDoubleTerm_eq_row a q n m
    _ = evenTerm a q n := by
      rw [hsplit]
      unfold qBinomialTerm qBinomialCoefficient evenTerm
      rw [div_eq_mul_inv]
      have hpower : (q ^ 2) ^ n = q ^ (2 * n) := by rw [← pow_mul]
      calc
        RNotes.Upstream.finiteQPoch (-a * q) (q ^ 2) n *
              qPochhammerInfinity ((-a * q) * (q ^ 2) ^ n) (q ^ 2) *
              (RNotes.Upstream.finiteQPoch (-a) (q ^ 2) n *
                (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ *
                (q ^ 2) ^ n *
                qBinomialSeries 0 (q ^ 2)
                  ((-a * q) * (q ^ 2) ^ n)) =
            (RNotes.Upstream.finiteQPoch (-a) (q ^ 2) n *
                RNotes.Upstream.finiteQPoch (-a * q) (q ^ 2) n) *
              (q ^ 2) ^ n *
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ *
              (qPochhammerInfinity ((-a * q) * (q ^ 2) ^ n) (q ^ 2) *
                qBinomialSeries 0 (q ^ 2)
                  ((-a * q) * (q ^ 2) ^ n)) := by ring
        _ = (RNotes.Upstream.finiteQPoch (-a) (q ^ 2) n *
                RNotes.Upstream.finiteQPoch (-a * q) (q ^ 2) n) *
              (q ^ 2) ^ n *
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ := by
          rw [hseries, mul_one]
        _ = RNotes.Upstream.finiteQPoch (-a) q (2 * n) *
              (q ^ 2) ^ n *
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ := by
          rw [hparity]
        _ = RNotes.Upstream.finiteQPoch (-a) q (2 * n) *
              q ^ (2 * n) *
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ := by
          rw [hpower]

theorem evenDoubleTerm_eq_column (a q : ℂ) (n m : ℕ) :
    evenDoubleTerm a q n m =
      qBinomialTerm 0 (q ^ 2) (-a * q) m *
        qBinomialTerm (-a) (q ^ 2)
          ((q ^ 2) * (q ^ 2) ^ m) n := by
  unfold evenDoubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Column evaluation produces the left summand of Entry 1.6.4, together
with the global factor `(-a*q^2;q^2)_infinity`. -/
theorem product_mul_evenColumn (a q : ℂ) (m : ℕ)
    (hlocal : localDomain a q) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) *
        (∑' n : ℕ, evenDoubleTerm a q n m) =
      qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
        Entry_1_6_4.leftTerm a q m := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hlocal.1
  have harg : ‖(q ^ 2) * (q ^ 2) ^ m‖ < 1 := by
    have hp : ‖q ^ 2‖ ^ m ≤ 1 :=
      pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
    have hp' : ‖(q ^ 2) ^ m‖ ≤ 1 := by
      simpa only [norm_pow] using hp
    calc
      ‖(q ^ 2) * (q ^ 2) ^ m‖ = ‖q ^ 2‖ * ‖(q ^ 2) ^ m‖ := by
        rw [norm_mul]
      _ ≤ ‖q ^ 2‖ * 1 :=
        mul_le_mul_of_nonneg_left hp' (norm_nonneg (q ^ 2))
      _ = ‖q ^ 2‖ := by ring
      _ < 1 := hq2
  have hseries := qBinomialTheorem_crossMultiplied (-a) (q ^ 2)
    ((q ^ 2) * (q ^ 2) ^ m) hq2 harg
  have hqsplit := qPochhammerInfinity_eq_finite_mul_shift
    (q ^ 2) (q ^ 2) hq2 m
  have hasplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q ^ 2) (q ^ 2) hq2 m
  have hqden := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 m
  have haden := Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-a * q ^ 2) (q ^ 2)
      (by
        rw [norm_mul, norm_neg, norm_pow]
        have hqle : ‖q‖ ≤ 1 := hlocal.1.le
        rw [show ‖a‖ * ‖q‖ ^ 2 = (‖a‖ * ‖q‖) * ‖q‖ by ring]
        calc
          (‖a‖ * ‖q‖) * ‖q‖ ≤ (‖a‖ * ‖q‖) * 1 :=
            mul_le_mul_of_nonneg_left hqle
              (mul_nonneg (norm_nonneg a) (norm_nonneg q))
          _ = ‖a * q‖ := by rw [norm_mul]; ring
          _ < 1 := hlocal.2)
      hq2 m
  have hseries' :
      qPochhammerInfinity ((q ^ 2) * (q ^ 2) ^ m) (q ^ 2) *
          qBinomialSeries (-a) (q ^ 2) ((q ^ 2) * (q ^ 2) ^ m) =
        qPochhammerInfinity ((-a * q ^ 2) * (q ^ 2) ^ m) (q ^ 2) := by
    convert hseries using 1; ring
  calc
    qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (∑' n : ℕ, evenDoubleTerm a q n m) =
        qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (qBinomialTerm 0 (q ^ 2) (-a * q) m *
            qBinomialSeries (-a) (q ^ 2)
              ((q ^ 2) * (q ^ 2) ^ m)) := by
      congr 1
      rw [qBinomialSeries, ← tsum_mul_left]
      exact tsum_congr fun n => evenDoubleTerm_eq_column a q n m
    _ = qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
        Entry_1_6_4.leftTerm a q m := by
      rw [hqsplit, hasplit]
      unfold qBinomialTerm qBinomialCoefficient Entry_1_6_4.leftTerm
      rw [Entry_1_3_2.finiteQPoch_zero_parameter]
      rw [div_eq_mul_inv]
      calc
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m *
              qPochhammerInfinity ((q ^ 2) * (q ^ 2) ^ m) (q ^ 2) *
              (1 * (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m)⁻¹ *
                (-a * q) ^ m *
                qBinomialSeries (-a) (q ^ 2)
                  ((q ^ 2) * (q ^ 2) ^ m)) =
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m *
                (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m)⁻¹) *
              ((-a * q) ^ m *
                (qPochhammerInfinity ((q ^ 2) * (q ^ 2) ^ m) (q ^ 2) *
                  qBinomialSeries (-a) (q ^ 2)
                    ((q ^ 2) * (q ^ 2) ^ m))) := by ring
        _ = (-a * q) ^ m *
              qPochhammerInfinity ((-a * q ^ 2) * (q ^ 2) ^ m) (q ^ 2) := by
          rw [mul_inv_cancel₀ hqden, one_mul, hseries']
        _ = (RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) m *
                (RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) m)⁻¹) *
              ((-a * q) ^ m *
                qPochhammerInfinity ((-a * q ^ 2) * (q ^ 2) ^ m) (q ^ 2)) := by
          rw [mul_inv_cancel₀ haden, one_mul]
        _ = RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) m *
              qPochhammerInfinity ((-a * q ^ 2) * (q ^ 2) ^ m) (q ^ 2) *
              ((-a * q) ^ m *
                (RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) m)⁻¹) := by
          ring

/-- The second row/column evaluation is the first equality in (1.7.7). -/
theorem evenSeries_heine_local (a q : ℂ) (hlocal : localDomain a q) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) * evenSeries a q =
      qPochhammerInfinity (-a * q) (q ^ 2) *
        qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
          Entry_1_6_4.leftSeries a q := by
  have hdouble := evenDoubleTerm_summable a q hlocal
  have hrows :
      qPochhammerInfinity (-a * q) (q ^ 2) *
          (∑' p : ℕ × ℕ, evenDoubleTerm a q p.1 p.2) =
        evenSeries a q := by
    rw [evenSeries]
    calc
      qPochhammerInfinity (-a * q) (q ^ 2) *
            (∑' p : ℕ × ℕ, evenDoubleTerm a q p.1 p.2) =
          qPochhammerInfinity (-a * q) (q ^ 2) *
            (∑' n : ℕ, ∑' m : ℕ, evenDoubleTerm a q n m) := by
        congr 1
        exact (hdouble.hasSum.prod_fiberwise fun n =>
          (hdouble.prod_factor n).hasSum).tsum_eq.symm
      _ = ∑' n : ℕ, qPochhammerInfinity (-a * q) (q ^ 2) *
            (∑' m : ℕ, evenDoubleTerm a q n m) := by
        rw [tsum_mul_left]
      _ = ∑' n : ℕ, evenTerm a q n := by
        exact tsum_congr fun n => product_mul_evenRow a q n hlocal
  have hcols :
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (∑' p : ℕ × ℕ, evenDoubleTerm a q p.1 p.2) =
        qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
          Entry_1_6_4.leftSeries a q := by
    rw [Entry_1_6_4.leftSeries]
    calc
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
            (∑' p : ℕ × ℕ, evenDoubleTerm a q p.1 p.2) =
          qPochhammerInfinity (q ^ 2) (q ^ 2) *
            (∑' m : ℕ, ∑' n : ℕ, evenDoubleTerm a q n m) := by
        congr 1
        rw [hdouble.tsum_comm]
        exact (hdouble.hasSum.prod_fiberwise fun n =>
          (hdouble.prod_factor n).hasSum).tsum_eq.symm
      _ = ∑' m : ℕ, qPochhammerInfinity (q ^ 2) (q ^ 2) *
            (∑' n : ℕ, evenDoubleTerm a q n m) := by
        rw [tsum_mul_left]
      _ = ∑' m : ℕ, qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
            Entry_1_6_4.leftTerm a q m := by
        exact tsum_congr fun m => product_mul_evenColumn a q m hlocal
      _ = qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
            ∑' m : ℕ, Entry_1_6_4.leftTerm a q m := by
        rw [tsum_mul_left]
  calc
    qPochhammerInfinity (q ^ 2) (q ^ 2) * evenSeries a q =
        qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (qPochhammerInfinity (-a * q) (q ^ 2) *
            (∑' p : ℕ × ℕ, evenDoubleTerm a q p.1 p.2)) := by
      rw [hrows]
    _ = qPochhammerInfinity (-a * q) (q ^ 2) *
          (qPochhammerInfinity (q ^ 2) (q ^ 2) *
            (∑' p : ℕ × ℕ, evenDoubleTerm a q p.1 p.2)) := by ring
    _ = qPochhammerInfinity (-a * q) (q ^ 2) *
          (qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
            Entry_1_6_4.leftSeries a q) := by rw [hcols]
    _ = _ := by ring

/-- On the local disk, multiplying the right side of Entry 1.6.4 by its
global denominator product gives the continued right series term by term. -/
theorem product_mul_entry164RightSeries (a q : ℂ)
    (hlocal : localDomain a q) :
    qPochhammerInfinity (-a * q) q * Entry_1_6_4.rightSeries a q =
      continuedRightSeries a q := by
  rw [Entry_1_6_4.rightSeries, continuedRightSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q) q hlocal.1 n
  have hden := Entry_1_6_4.rightDenominatorAdmissible a q hlocal n
  rw [hsplit]
  unfold Entry_1_6_4.rightTerm continuedRightTerm
  rw [div_eq_mul_inv]
  calc
    RNotes.Upstream.finiteQPoch (-a * q) q n *
          qPochhammerInfinity ((-a * q) * q ^ n) q *
          (((-1 : ℂ) ^ n * a ^ n *
              q ^ RNotesQseries.triangular n) *
            (RNotes.Upstream.finiteQPoch (-a * q) q n)⁻¹) =
        (RNotes.Upstream.finiteQPoch (-a * q) q n *
            (RNotes.Upstream.finiteQPoch (-a * q) q n)⁻¹) *
          (((-1 : ℂ) ^ n * a ^ n) *
            q ^ RNotesQseries.triangular n *
            qPochhammerInfinity ((-a * q) * q ^ n) q) := by ring
    _ = ((-1 : ℂ) ^ n * a ^ n) *
          q ^ RNotesQseries.triangular n *
          qPochhammerInfinity ((-a * q) * q ^ n) q := by
      rw [mul_inv_cancel₀ hden, one_mul]
    _ = (-a) ^ n * q ^ RNotesQseries.triangular n *
          qPochhammerInfinity ((-a * q) * q ^ n) q := by
      rw [show (-a) ^ n = (-1 : ℂ) ^ n * a ^ n by
        rw [show -a = (-1 : ℂ) * a by ring, mul_pow]]

/-- Equation (1.7.7), in the denominator-free form needed by Entry 1.7.1. -/
theorem equation_1_7_7_continued_local (a q : ℂ)
    (hlocal : localDomain a q) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) * evenSeries a q =
      continuedRightSeries a q := by
  have h164 := Entry_1_6_4.identity a q hlocal
  rw [Entry_1_6_4.statement] at h164
  have hparity := qPochhammerInfinity_even_odd (-a * q) q hlocal.1
  have hparity' :
      qPochhammerInfinity (-a * q) q =
        qPochhammerInfinity (-a * q) (q ^ 2) *
          qPochhammerInfinity (-a * q ^ 2) (q ^ 2) := by
    convert hparity using 1; ring_nf
  calc
    qPochhammerInfinity (q ^ 2) (q ^ 2) * evenSeries a q =
        qPochhammerInfinity (-a * q) (q ^ 2) *
          qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
            Entry_1_6_4.leftSeries a q := evenSeries_heine_local a q hlocal
    _ = qPochhammerInfinity (-a * q) q *
          Entry_1_6_4.rightSeries a q := by rw [← hparity', h164]
    _ = continuedRightSeries a q :=
      product_mul_entry164RightSeries a q hlocal

/-- The full corrected identity on the temporary local disk. -/
theorem correctedIdentity_local (a q : ℂ) (hlocal : localDomain a q)
    (hq0 : q ≠ 0) : correctedStatement a q := by
  rw [correctedStatement]
  exact (parity_combined_local a q hlocal hq0).trans
    (equation_1_7_7_continued_local a q hlocal)

/-! ## An entire power-series model of the continued right side -/

/-- Expanding the shifted product in a continued right summand gives this
absolutely summable double kernel. -/
noncomputable def continuedDoubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  secondLeftTerm a q n *
    Entry_1_4_6.eulerParameterTerm q (a * q ^ n) m

theorem secondLeftTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (secondLeftTerm a q) := by
  have hmajor := EntirePochSeries.summable_pow_mul_triangular
    ‖a‖ q (norm_nonneg a) hq
  apply hmajor.of_norm_bounded
  intro n
  simp [secondLeftTerm, norm_pow]

theorem continuedDoubleTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (continuedDoubleTerm a q)) := by
  have hleft := secondLeftTerm_summable a q hq
  have hright := Entry_1_4_8.eulerParameterSeries_summable q a hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖secondLeftTerm a q p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm q a p.2‖) :=
    hleft.norm.mul_of_nonneg hright.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have heuler :
      ‖Entry_1_4_6.eulerParameterTerm q (a * q ^ n) m‖ ≤
        ‖Entry_1_4_6.eulerParameterTerm q a m‖ := by
    unfold Entry_1_4_6.eulerParameterTerm
    rw [mul_pow]
    simp only [norm_mul, norm_div, norm_pow]
    rw [← pow_mul]
    gcongr
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg a) m) hcross
  change ‖secondLeftTerm a q n *
      Entry_1_4_6.eulerParameterTerm q (a * q ^ n) m‖ ≤
    ‖secondLeftTerm a q n‖ *
      ‖Entry_1_4_6.eulerParameterTerm q a m‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left heuler (norm_nonneg _)

theorem continuedRow_eq (a q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    (∑' m : ℕ, continuedDoubleTerm a q n m) =
      continuedRightTerm a q n := by
  calc
    (∑' m : ℕ, continuedDoubleTerm a q n m) =
        secondLeftTerm a q n *
          Entry_1_4_6.eulerParameterSeries q (a * q ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, ← tsum_mul_left]
      exact tsum_congr fun m => rfl
    _ = continuedRightTerm a q n := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q (a * q ^ n) hq]
      unfold secondLeftTerm continuedRightTerm
      congr 2
      ring

theorem continuedRightSeries_eq_doubleSeries (a q : ℂ)
    (hq : chapterDomain q) :
    continuedRightSeries a q =
      ∑' p : ℕ × ℕ, continuedDoubleTerm a q p.1 p.2 := by
  have hdouble := continuedDoubleTerm_summable a q hq
  have hiter : HasSum
      (fun n : ℕ => ∑' m : ℕ, continuedDoubleTerm a q n m)
      (∑' p : ℕ × ℕ, continuedDoubleTerm a q p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun n =>
      (hdouble.prod_factor n).hasSum
  rw [continuedRightSeries]
  calc
    (∑' n : ℕ, continuedRightTerm a q n) =
        ∑' n : ℕ, ∑' m : ℕ, continuedDoubleTerm a q n m := by
      exact tsum_congr fun n => (continuedRow_eq a q n hq).symm
    _ = ∑' p : ℕ × ℕ, continuedDoubleTerm a q p.1 p.2 := hiter.tsum_eq

/-- The finite coefficient left after regrouping the continued double
series by total degree. -/
noncomputable def continuedCoefficient (q : ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (k + 1),
    (-1 : ℂ) ^ (k - m) *
      (RNotes.Upstream.finiteQPoch q q m)⁻¹

noncomputable def entireRightTerm (a q : ℂ) (k : ℕ) : ℂ :=
  a ^ k * q ^ RNotesQseries.triangular k *
    continuedCoefficient q k

noncomputable def entireRightSeries (a q : ℂ) : ℂ :=
  ∑' k : ℕ, entireRightTerm a q k

theorem triangular_add (n m : ℕ) :
    RNotesQseries.triangular (n + m) =
      RNotesQseries.triangular n +
        RNotesQseries.triangular m + n * m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show n + (m + 1) = (n + m) + 1 by omega,
        RNotesQseries.triangular_succ,
        RNotesQseries.triangular_succ, ih]
      simp only [Nat.succ_eq_add_one]
      rw [Nat.mul_add]
      omega

theorem continuedDoubleTerm_totalDegree (a q : ℂ) (k m : ℕ)
    (hm : m ≤ k) :
    continuedDoubleTerm a q (k - m) m =
      a ^ k * q ^ RNotesQseries.triangular k *
        ((-1 : ℂ) ^ (k - m) *
          (RNotes.Upstream.finiteQPoch q q m)⁻¹) := by
  have hsum : k - m + m = k := Nat.sub_add_cancel hm
  have htri := triangular_add (k - m) m
  rw [hsum] at htri
  have ha : a ^ (k - m) * a ^ m = a ^ k := by
    rw [← pow_add, hsum]
  have hqpow :
      q ^ RNotesQseries.triangular (k - m) *
          (q ^ (k - m)) ^ m *
            q ^ RNotesQseries.triangular m =
        q ^ RNotesQseries.triangular k := by
    rw [← pow_mul, ← pow_add, ← pow_add, htri]
    congr 1
    omega
  unfold continuedDoubleTerm secondLeftTerm
    Entry_1_4_6.eulerParameterTerm
  rw [div_eq_mul_inv, mul_pow]
  rw [show (-a) ^ (k - m) =
      (-1 : ℂ) ^ (k - m) * a ^ (k - m) by
    rw [show -a = (-1 : ℂ) * a by ring, mul_pow]]
  calc
    (-1) ^ (k - m) * a ^ (k - m) *
          q ^ RNotesQseries.triangular (k - m) *
          (a ^ m * (q ^ (k - m)) ^ m *
            q ^ RNotesQseries.triangular m *
              (RNotes.Upstream.finiteQPoch q q m)⁻¹) =
        (-1) ^ (k - m) * (a ^ (k - m) * a ^ m) *
          (q ^ RNotesQseries.triangular (k - m) *
            (q ^ (k - m)) ^ m *
              q ^ RNotesQseries.triangular m) *
                (RNotes.Upstream.finiteQPoch q q m)⁻¹ := by ring
    _ = a ^ k * q ^ RNotesQseries.triangular k *
          ((-1) ^ (k - m) *
            (RNotes.Upstream.finiteQPoch q q m)⁻¹) := by
      rw [ha, hqpow]
      ring

theorem continuedAntidiagonal_eq_entireRightTerm
    (a q : ℂ) (k : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      continuedDoubleTerm a q p.1 p.2) = entireRightTerm a q k := by
  let f : ℕ × ℕ → ℂ := fun p => continuedDoubleTerm a q p.1 p.2
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        continuedDoubleTerm a q p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          continuedDoubleTerm a q p.2 p.1 := by
      first | exact (Finset.Nat.sum_antidiagonal_swap (n := k) (f := f)).symm
            | (have hsimpa_aux := (Finset.Nat.sum_antidiagonal_swap (n := k) (f := f)).symm; simp only [f] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := (Finset.Nat.sum_antidiagonal_swap (n := k) (f := f)).symm; simp only [f] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta f; simpa only [f] using (Finset.Nat.sum_antidiagonal_swap (n := k) (f := f)).symm)
            | simpa only [f] using (Finset.Nat.sum_antidiagonal_swap (n := k) (f := f)).symm
    _ = ∑ m ∈ Finset.range (k + 1),
          continuedDoubleTerm a q (k - m) m := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = entireRightTerm a q k := by
      rw [entireRightTerm, continuedCoefficient, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hmk : m ≤ k := by
        exact Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      rw [continuedDoubleTerm_totalDegree a q k m hmk]

theorem continuedDoubleSeries_eq_entireRightSeries
    (a q : ℂ) (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, continuedDoubleTerm a q p.1 p.2) =
      entireRightSeries a q := by
  have hdouble := continuedDoubleTerm_summable a q hq
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun y : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      continuedDoubleTerm a q (y.2 : ℕ × ℕ).1 (y.2 : ℕ × ℕ).2) :=
    e.summable_iff.mpr hdouble
  rw [entireRightSeries]
  calc
    (∑' p : ℕ × ℕ, continuedDoubleTerm a q p.1 p.2) =
        ∑' y : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          continuedDoubleTerm a q (y.2 : ℕ × ℕ).1
            (y.2 : ℕ × ℕ).2 := by
      exact (e.tsum_eq
        (fun p : ℕ × ℕ => continuedDoubleTerm a q p.1 p.2)).symm
    _ = ∑' k : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          continuedDoubleTerm a q (p : ℕ × ℕ).1
            (p : ℕ × ℕ).2 := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          continuedDoubleTerm a q p.1 p.2 := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => continuedDoubleTerm a q p.1 p.2)
    _ = ∑' k : ℕ, entireRightTerm a q k := by
      exact tsum_congr fun k => continuedAntidiagonal_eq_entireRightTerm a q k

/-- The cancelled product-tail presentation is exactly the entire
total-degree power series. -/
theorem continuedRightSeries_eq_entireRightSeries
    (a q : ℂ) (hq : chapterDomain q) :
    continuedRightSeries a q = entireRightSeries a q :=
  (continuedRightSeries_eq_doubleSeries a q hq).trans
    (continuedDoubleSeries_eq_entireRightSeries a q hq)

/-! ## A bounded-product normal-convergence engine -/

/-!
The exponential finite-product estimate used by earlier entries is too crude
for the first series here, whose fixed coefficient has only geometric decay.
The elementary observation needed instead is that, on a compact parameter
disk, the factors are dominated by

`1 + R * ‖c‖ * ‖Q‖^j`.

Their partial products stay bounded because `‖Q‖ < 1`.  Keeping this sharper
majorant also bounds the derivative by only a linear factor in the truncation
length.  This is the analytic form of the elementary infinite-product
argument implicit in the notebook.
-/

/-- Positive finite-product majorant on the disk `‖z‖ ≤ R`. -/
noncomputable def pochDiskMajorant
    (c Q : ℂ) (R : ℝ) (n : ℕ) : ℝ :=
  ‖RNotes.Upstream.finiteQPoch
      (((-(R * ‖c‖) : ℝ) : ℂ)) (((‖Q‖ : ℝ) : ℂ)) n‖

theorem pochDiskMajorant_nonneg (c Q : ℂ) (R : ℝ) (n : ℕ) :
    0 ≤ pochDiskMajorant c Q R n := norm_nonneg _

theorem pochDiskMajorant_succ (c Q : ℂ) (R : ℝ)
    (hR : 0 ≤ R) (n : ℕ) :
    pochDiskMajorant c Q R (n + 1) =
      pochDiskMajorant c Q R n *
        (1 + R * ‖c‖ * ‖Q‖ ^ n) := by
  rw [pochDiskMajorant, RNotes.Upstream.finiteQPoch_succ, norm_mul]
  congr 1
  rw [show
      1 - (((-(R * ‖c‖) : ℝ) : ℂ)) * (((‖Q‖ : ℝ) : ℂ)) ^ n =
        (((1 + R * ‖c‖ * ‖Q‖ ^ n : ℝ) : ℂ)) by
    push_cast
    ring]
  rw [Complex.norm_real, Real.norm_of_nonneg]
  positivity

/-- A finite q-Pochhammer on a compact disk is bounded by the positive
factor-by-factor majorant. -/
theorem norm_finiteQPoch_le_pochDiskMajorant
    (c Q z : ℂ) (R : ℝ) (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖RNotes.Upstream.finiteQPoch (z * c) Q n‖ ≤
      pochDiskMajorant c Q R n := by
  induction n with
  | zero => simp [pochDiskMajorant]
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, norm_mul,
        pochDiskMajorant_succ c Q R hR n]
      have hfactor :
          ‖1 - z * c * Q ^ n‖ ≤ 1 + R * ‖c‖ * ‖Q‖ ^ n := by
        calc
          ‖1 - z * c * Q ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖z * c * Q ^ n‖ :=
            norm_sub_le _ _
          _ = 1 + ‖z‖ * ‖c‖ * ‖Q‖ ^ n := by
            rw [norm_one, norm_mul, norm_mul, norm_pow]
          _ ≤ 1 + R * ‖c‖ * ‖Q‖ ^ n := by gcongr
      exact mul_le_mul ih hfactor (norm_nonneg _)
        (pochDiskMajorant_nonneg c Q R n)

/-- The derivative of the compact-disk finite product costs only a linear
factor when the convergent product majorant is retained. -/
theorem norm_parameterDeriv_le_pochDiskMajorant
    (c Q z : ℂ) (R : ℝ) (hQ : chapterDomain Q)
    (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖EntirePochSeries.parameterDeriv c Q n z‖ ≤
      (n : ℝ) * ‖c‖ * pochDiskMajorant c Q R n := by
  induction n with
  | zero => simp [EntirePochSeries.parameterDeriv]
  | succ n ih =>
      have hfactor :
          ‖1 - z * c * Q ^ n‖ ≤ 1 + R * ‖c‖ * ‖Q‖ ^ n := by
        calc
          ‖1 - z * c * Q ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖z * c * Q ^ n‖ :=
            norm_sub_le _ _
          _ = 1 + ‖z‖ * ‖c‖ * ‖Q‖ ^ n := by
            rw [norm_one, norm_mul, norm_mul, norm_pow]
          _ ≤ 1 + R * ‖c‖ * ‖Q‖ ^ n := by gcongr
      have hqpow : ‖Q ^ n‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg Q) hQ.le
      have hfinite :=
        norm_finiteQPoch_le_pochDiskMajorant c Q z R hR hz n
      have hmajor0 := pochDiskMajorant_nonneg c Q R n
      have hfactor1 : 1 ≤ 1 + R * ‖c‖ * ‖Q‖ ^ n := by
        exact le_add_of_nonneg_right (by positivity)
      rw [EntirePochSeries.parameterDeriv,
        pochDiskMajorant_succ c Q R hR n]
      calc
        ‖EntirePochSeries.parameterDeriv c Q n z *
              (1 - z * c * Q ^ n) +
            RNotes.Upstream.finiteQPoch (z * c) Q n *
              (-(c * Q ^ n))‖ ≤
            ‖EntirePochSeries.parameterDeriv c Q n z‖ *
                ‖1 - z * c * Q ^ n‖ +
              ‖RNotes.Upstream.finiteQPoch (z * c) Q n‖ *
                ‖-(c * Q ^ n)‖ := by
          simpa only [norm_mul] using norm_add_le
            (EntirePochSeries.parameterDeriv c Q n z *
              (1 - z * c * Q ^ n))
            (RNotes.Upstream.finiteQPoch (z * c) Q n *
              (-(c * Q ^ n)))
        _ ≤ ((n : ℝ) * ‖c‖ * pochDiskMajorant c Q R n) *
                (1 + R * ‖c‖ * ‖Q‖ ^ n) +
              pochDiskMajorant c Q R n * ‖c‖ := by
          apply add_le_add
          · exact mul_le_mul ih hfactor (norm_nonneg _) (by positivity)
          · rw [norm_neg, norm_mul]
            calc
              ‖RNotes.Upstream.finiteQPoch (z * c) Q n‖ *
                    (‖c‖ * ‖Q ^ n‖) ≤
                  pochDiskMajorant c Q R n * (‖c‖ * ‖Q ^ n‖) := by
                gcongr
              _ ≤ pochDiskMajorant c Q R n * ‖c‖ := by
                have hcq : ‖c‖ * ‖Q ^ n‖ ≤ ‖c‖ := by
                  simpa using
                    (mul_le_mul_of_nonneg_left hqpow (norm_nonneg c))
                exact mul_le_mul_of_nonneg_left hcq hmajor0
        _ ≤ ((n : ℝ) * ‖c‖ * pochDiskMajorant c Q R n) *
                (1 + R * ‖c‖ * ‖Q‖ ^ n) +
              (pochDiskMajorant c Q R n * ‖c‖) *
                (1 + R * ‖c‖ * ‖Q‖ ^ n) := by
          exact add_le_add_right
            (le_mul_of_one_le_right
              (mul_nonneg hmajor0 (norm_nonneg c)) hfactor1) _
        _ = (((n + 1 : ℕ) : ℝ) * ‖c‖) *
              (pochDiskMajorant c Q R n *
                (1 + R * ‖c‖ * ‖Q‖ ^ n)) := by
          rw [Nat.cast_succ]
          ring

/-- The positive product majorants are uniformly bounded in the truncation
length. -/
theorem exists_pochDiskMajorant_bound
    (c Q : ℂ) (R : ℝ) (hQ : chapterDomain Q) :
    ∃ C : ℝ, ∀ n : ℕ, pochDiskMajorant c Q R n ≤ C := by
  have hbase : ‖(((‖Q‖ : ℝ) : ℂ))‖ < 1 := by
    first | exact hQ | (have hsimpa_aux := hQ; simp [Complex.norm_real, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hQ; simp [Complex.norm_real, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Complex.norm_real; simpa [Complex.norm_real, chapterDomain] using hQ) | (delta chapterDomain; simpa [Complex.norm_real, chapterDomain] using hQ) | simpa [Complex.norm_real, chapterDomain] using hQ
  obtain ⟨C, hC⟩ := Entry_1_4_3.exists_finiteQPoch_norm_bound
    (((-(R * ‖c‖) : ℝ) : ℂ)) (((‖Q‖ : ℝ) : ℂ)) hbase
  exact ⟨C, fun n => hC n⟩

theorem evenLinearPochSeriesDerivTerm_norm_le
    (c Q : ℂ) (weight : ℕ → ℂ) (R C : ℝ)
    (hQ : chapterDomain Q) (hR : 0 ≤ R)
    (hC : ∀ n : ℕ, pochDiskMajorant c Q R n ≤ C)
    (n : ℕ) (y : ℂ) (hy : ‖y‖ ≤ R) :
    ‖Entry_1_4_16.evenLinearPochSeriesDerivTerm c Q weight y n‖ ≤
      (2 * ‖c‖ * C) * ((n : ℝ) * ‖weight n‖) := by
  have hd := norm_parameterDeriv_le_pochDiskMajorant
    c Q y R hQ hR hy (2 * n)
  rw [Entry_1_4_16.evenLinearPochSeriesDerivTerm, norm_mul]
  calc
    ‖EntirePochSeries.parameterDeriv c Q (2 * n) y‖ * ‖weight n‖ ≤
        (((2 * n : ℕ) : ℝ) * ‖c‖ *
          pochDiskMajorant c Q R (2 * n)) * ‖weight n‖ := by
      gcongr
    _ ≤ (((2 * n : ℕ) : ℝ) * ‖c‖ * C) * ‖weight n‖ := by
      gcongr
      exact hC (2 * n)
    _ = (2 * ‖c‖ * C) * ((n : ℝ) * ‖weight n‖) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- Sharper normal convergence for even finite-product series: geometric
fixed weights suffice, rather than weights absorbing every exponential. -/
theorem differentiable_evenLinearPochSeries_of_summable
    (c Q : ℂ) (weight : ℕ → ℂ) (hQ : chapterDomain Q)
    (hsum : Summable (fun n : ℕ => ‖weight n‖))
    (hderiv : Summable (fun n : ℕ => (n : ℝ) * ‖weight n‖)) :
    Differentiable ℂ (Entry_1_4_16.evenLinearPochSeries c Q weight) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hzR : ‖z‖ ≤ R := by dsimp [R]; linarith
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  obtain ⟨C, hC⟩ := exists_pochDiskMajorant_bound c Q R hQ
  have hC0 : 0 ≤ C :=
    (pochDiskMajorant_nonneg c Q R 0).trans (hC 0)
  have htermMajor := hsum.mul_left C
  have hderivMajor := hderiv.mul_left (2 * ‖c‖ * C)
  have hsumz : Summable (fun n : ℕ =>
      Entry_1_4_16.evenLinearPochSeriesTerm c Q weight z n) := by
    apply htermMajor.of_norm_bounded
    intro n
    rw [Entry_1_4_16.evenLinearPochSeriesTerm, norm_mul]
    gcongr
    exact (norm_finiteQPoch_le_pochDiskMajorant
      c Q z R hR0 hzR (2 * n)).trans (hC (2 * n))
  exact
    (hasDerivAt_tsum_of_isPreconnected hderivMajor Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun n y _hy =>
        Entry_1_4_16.hasDerivAt_evenLinearPochSeriesTerm c Q weight y n)
      (fun n y hy => evenLinearPochSeriesDerivTerm_norm_le
        c Q weight R C hQ hR0 hC n y (by
          have hymem := Metric.mem_ball.mp hy
          simpa [dist_zero_left] using hymem.le))
      hzball hsumz hzball).differentiableAt

/-! ## Entire dependence of the two sides -/

/-- Fixed geometric weight remaining after the first factor of
`(-a;q)_(2n+1)` is removed. -/
noncomputable def firstTailWeight (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n + 1) /
    RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1)

theorem firstTailWeight_norm_bound (q : ℂ) (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖firstTailWeight q n‖ ≤
        C * ‖q‖ * ‖q ^ 2‖ ^ n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hinf : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  obtain ⟨C, hC⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    q (q ^ 2) hq2 hinf
  have hC0 : 0 ≤ C :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q (q ^ 2) 0)⁻¹).trans
      (hC 0)
  refine ⟨C, hC0, fun n => ?_⟩
  have hpow : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
    rw [pow_add, pow_mul]
    ring
  rw [firstTailWeight, div_eq_mul_inv, hpow, norm_mul, norm_mul, norm_pow]
  calc
    ‖q‖ * ‖q ^ 2‖ ^ n *
          ‖(RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))⁻¹‖ ≤
        ‖q‖ * ‖q ^ 2‖ ^ n * C := by
      gcongr
      exact hC (n + 1)
    _ = C * ‖q‖ * ‖q ^ 2‖ ^ n := by ring

theorem firstTailWeight_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (fun n : ℕ => ‖firstTailWeight q n‖) := by
  obtain ⟨C, hC0, hC⟩ := firstTailWeight_norm_bound q hq
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hs :=
    (summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left
      (C * ‖q‖)
  refine hs.of_nonneg_of_le (fun n => norm_nonneg _) ?_
  intro n
  exact hC n

theorem firstTailWeight_nat_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (fun n : ℕ => (n : ℝ) * ‖firstTailWeight q n‖) := by
  obtain ⟨C, hC0, hC⟩ := firstTailWeight_norm_bound q hq
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hpoly : Summable (fun n : ℕ =>
      (n : ℝ) * ‖q ^ 2‖ ^ n) := by
    have hs := summable_norm_pow_mul_geometric_of_norm_lt_one
      (R := ℂ) 1 hq2
    simpa [norm_mul, norm_pow, norm_natCast] using hs
  have hs := hpoly.mul_left (C * ‖q‖)
  refine hs.of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  calc
    (n : ℝ) * ‖firstTailWeight q n‖ ≤
        (n : ℝ) * (C * ‖q‖ * ‖q ^ 2‖ ^ n) := by
      gcongr
      exact hC n
    _ = (C * ‖q‖) * ((n : ℝ) * ‖q ^ 2‖ ^ n) := by ring

theorem finitePoch_odd_split (a q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-a) q (2 * n + 1) =
      (1 + a) * RNotes.Upstream.finiteQPoch (a * (-q)) q (2 * n) := by
  have h := finiteQPoch_add (-a) q 1 (2 * n)
  rw [show 2 * n + 1 = 1 + 2 * n by omega, h]
  simp only [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_zero, pow_zero, mul_one]
  congr 1 <;> ring

theorem firstLeftSeries_eq_evenLinearPochSeries (a q : ℂ) :
    firstLeftSeries a q =
      (1 + a) * Entry_1_4_16.evenLinearPochSeries
        (-q) q (firstTailWeight q) a := by
  rw [firstLeftSeries, Entry_1_4_16.evenLinearPochSeries,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold firstLeftTerm Entry_1_4_16.evenLinearPochSeriesTerm
    firstTailWeight
  rw [finitePoch_odd_split]
  ring

theorem differentiable_firstLeftSeries (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (fun a : ℂ => firstLeftSeries a q) := by
  have htail := differentiable_evenLinearPochSeries_of_summable
    (-q) q (firstTailWeight q) hq
    (firstTailWeight_summable q hq)
    (firstTailWeight_nat_summable q hq)
  have hfactor : Differentiable ℂ (fun a : ℂ => 1 + a) :=
    (differentiable_const (1 : ℂ)).add differentiable_id
  have hproduct := hfactor.mul htail
  first | exact hproduct
        | (have hsimpa_aux := hproduct; simp only [firstLeftSeries_eq_evenLinearPochSeries, Differentiable] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := hproduct; simp only [firstLeftSeries_eq_evenLinearPochSeries, Differentiable] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta firstLeftSeries_eq_evenLinearPochSeries; simpa only [firstLeftSeries_eq_evenLinearPochSeries, Differentiable] using hproduct)
        | (delta Differentiable; simpa only [firstLeftSeries_eq_evenLinearPochSeries, Differentiable] using hproduct)
        | simpa only [firstLeftSeries_eq_evenLinearPochSeries, Differentiable] using hproduct

noncomputable def secondLeftDerivTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) * (-a) ^ (n - 1) * (-1) *
    q ^ RNotesQseries.triangular n

theorem hasDerivAt_secondLeftTerm (a q : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => secondLeftTerm z q n)
      (secondLeftDerivTerm a q n) a := by
  simpa [secondLeftTerm, secondLeftDerivTerm, mul_assoc] using
    (((hasDerivAt_id a).neg.pow n).mul_const
      (q ^ RNotesQseries.triangular n))

theorem differentiable_secondLeftSeries (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (fun a : ℂ => secondLeftSeries a q) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  let K : ℝ := 1 + R
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have htermMajor := EntirePochSeries.summable_pow_mul_triangular
    K q hK0 hq
  have hderivMajor :=
    EntirePochSeries.summable_natCast_mul_pow_mul_triangular K q hK0 hq
  have hsumz : Summable (fun n : ℕ => secondLeftTerm z q n) := by
    apply htermMajor.of_norm_bounded
    intro n
    rw [secondLeftTerm, norm_mul, norm_pow, norm_neg]
    have hzK : ‖z‖ ≤ K := by dsimp [K, R]; linarith
    gcongr
  have hbound : ∀ n : ℕ, ∀ y : ℂ, y ∈ Metric.ball (0 : ℂ) R →
      ‖secondLeftDerivTerm y q n‖ ≤
        (n : ℝ) * K ^ n *
          ‖q ^ RNotesQseries.triangular n‖ := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := by
      have hymem := Metric.mem_ball.mp hy
      simpa [dist_zero_left] using hymem.le
    have hyK : ‖y‖ ≤ K := hyR.trans (by dsimp [K]; linarith)
    have hpow1 : ‖y‖ ^ (n - 1) ≤ K ^ (n - 1) :=
      pow_le_pow_left₀ (norm_nonneg y) hyK (n - 1)
    have hpow2 : K ^ (n - 1) ≤ K ^ n :=
      pow_le_pow_right₀ hK1 (Nat.sub_le n 1)
    simp only [secondLeftDerivTerm, norm_mul, norm_natCast, norm_pow,
      norm_neg, norm_one, mul_one]
    gcongr
    exact hpow1.trans hpow2
  change DifferentiableAt ℂ (fun a : ℂ => ∑' n : ℕ,
    secondLeftTerm a q n) z
  exact
    (hasDerivAt_tsum_of_isPreconnected hderivMajor Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun n y _hy => hasDerivAt_secondLeftTerm y q n)
      hbound hzball hsumz hzball).differentiableAt

theorem continuedCoefficient_norm_bound (q : ℂ) (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖continuedCoefficient q k‖ ≤ ((k + 1 : ℕ) : ℝ) * C := by
  obtain ⟨C, hC⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    q q hq (eulerPochhammerInfinity_ne_zero q hq)
  have hC0 : 0 ≤ C :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hC 0)
  refine ⟨C, hC0, fun k => ?_⟩
  rw [continuedCoefficient]
  calc
    ‖∑ m ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ (k - m) *
          (RNotes.Upstream.finiteQPoch q q m)⁻¹‖ ≤
        ∑ m ∈ Finset.range (k + 1),
          ‖(-1 : ℂ) ^ (k - m) *
            (RNotes.Upstream.finiteQPoch q q m)⁻¹‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range (k + 1), C := by
      apply Finset.sum_le_sum
      intro m hm
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hC m
    _ = ((k + 1 : ℕ) : ℝ) * C := by simp

noncomputable def entireRightDerivTerm (a q : ℂ) (k : ℕ) : ℂ :=
  (k : ℂ) * a ^ (k - 1) * q ^ RNotesQseries.triangular k *
    continuedCoefficient q k

theorem hasDerivAt_entireRightTerm (a q : ℂ) (k : ℕ) :
    HasDerivAt (fun z : ℂ => entireRightTerm z q k)
      (entireRightDerivTerm a q k) a := by
  simpa [entireRightTerm, entireRightDerivTerm, mul_assoc] using
    (((hasDerivAt_id a).pow k).mul_const
      (q ^ RNotesQseries.triangular k * continuedCoefficient q k))

theorem differentiable_entireRightSeries (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (fun a : ℂ => entireRightSeries a q) := by
  obtain ⟨C, hC0, hC⟩ := continuedCoefficient_norm_bound q hq
  intro z
  let R : ℝ := ‖z‖ + 1
  let K : ℝ := 1 + R
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have h2K0 : 0 ≤ 2 * K := mul_nonneg (by norm_num) hK0
  have h4K0 : 0 ≤ 4 * K := mul_nonneg (by norm_num) hK0
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have htermMajor : Summable (fun k : ℕ =>
      (2 * C) * ((2 * K) ^ k *
        ‖q ^ RNotesQseries.triangular k‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular
      (2 * K) q h2K0 hq).mul_left (2 * C)
  have hderivMajor : Summable (fun k : ℕ =>
      (2 * C) * ((4 * K) ^ k *
        ‖q ^ RNotesQseries.triangular k‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular
      (4 * K) q h4K0 hq).mul_left (2 * C)
  have hsumz : Summable (fun k : ℕ => entireRightTerm z q k) := by
    apply htermMajor.of_norm_bounded
    intro k
    have hzK : ‖z‖ ≤ K := by dsimp [K, R]; linarith
    have hpow := pow_le_pow_left₀ (norm_nonneg z) hzK k
    have hk : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by
      exact_mod_cast Nat.le_of_lt (k + 1).lt_two_pow_self
    rw [entireRightTerm, norm_mul, norm_mul, norm_pow]
    calc
      ‖z‖ ^ k * ‖q ^ RNotesQseries.triangular k‖ *
            ‖continuedCoefficient q k‖ ≤
          K ^ k * ‖q ^ RNotesQseries.triangular k‖ *
            (((k + 1 : ℕ) : ℝ) * C) := by
        gcongr
        exact hC k
      _ ≤ K ^ k * ‖q ^ RNotesQseries.triangular k‖ *
            (2 ^ (k + 1) * C) := by gcongr
      _ = (2 * C) * ((2 * K) ^ k *
            ‖q ^ RNotesQseries.triangular k‖) := by
        rw [pow_succ, mul_pow]
        ring
  have hbound : ∀ k : ℕ, ∀ y : ℂ, y ∈ Metric.ball (0 : ℂ) R →
      ‖entireRightDerivTerm y q k‖ ≤
        (2 * C) * ((4 * K) ^ k *
          ‖q ^ RNotesQseries.triangular k‖) := by
    intro k y hy
    have hyR : ‖y‖ ≤ R := by
      have hymem := Metric.mem_ball.mp hy
      simpa [dist_zero_left] using hymem.le
    have hyK : ‖y‖ ≤ K := hyR.trans (by dsimp [K]; linarith)
    have hpow1 : ‖y‖ ^ (k - 1) ≤ K ^ (k - 1) :=
      pow_le_pow_left₀ (norm_nonneg y) hyK (k - 1)
    have hpow2 : K ^ (k - 1) ≤ K ^ k :=
      pow_le_pow_right₀ hK1 (Nat.sub_le k 1)
    have hk : (k : ℝ) ≤ 2 ^ k := by
      exact_mod_cast Nat.le_of_lt k.lt_two_pow_self
    have hksucc : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by
      exact_mod_cast Nat.le_of_lt (k + 1).lt_two_pow_self
    have hpoly : (k : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 2 * 4 ^ k := by
      calc
        (k : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k * 2 ^ (k + 1) := by
          gcongr
        _ = 2 * 4 ^ k := by
          rw [pow_succ]
          rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by
            rw [← mul_pow]
            norm_num]
          ring
    simp only [entireRightDerivTerm, norm_mul, norm_natCast, norm_pow]
    calc
      (k : ℝ) * ‖y‖ ^ (k - 1) *
            ‖q‖ ^ RNotesQseries.triangular k *
              ‖continuedCoefficient q k‖ ≤
          (k : ℝ) * K ^ k *
            ‖q‖ ^ RNotesQseries.triangular k *
              (((k + 1 : ℕ) : ℝ) * C) := by
        gcongr
        · exact hpow1.trans hpow2
        · exact hC k
      _ = C * ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            (K ^ k * ‖q‖ ^ RNotesQseries.triangular k) := by ring
      _ ≤ C * (2 * 4 ^ k) *
            (K ^ k * ‖q‖ ^ RNotesQseries.triangular k) := by
        gcongr
      _ = (2 * C) * ((4 * K) ^ k *
            ‖q‖ ^ RNotesQseries.triangular k) := by
        rw [mul_pow]
        ring
  change DifferentiableAt ℂ (fun a : ℂ => ∑' k : ℕ,
    entireRightTerm a q k) z
  exact
    (hasDerivAt_tsum_of_isPreconnected hderivMajor Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun k y _hy => hasDerivAt_entireRightTerm y q k)
      hbound hzball hsumz hzball).differentiableAt

noncomputable def leftEntireFunction (q a : ℂ) : ℂ :=
  qPochhammerInfinity q (q ^ 2) *
    (firstLeftSeries a q + secondLeftSeries a q)

noncomputable def rightEntireFunction (q a : ℂ) : ℂ :=
  entireRightSeries a q

theorem differentiable_leftEntireFunction (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (leftEntireFunction q) := by
  exact ((differentiable_firstLeftSeries q hq).add
    (differentiable_secondLeftSeries q hq)).const_mul
      (qPochhammerInfinity q (q ^ 2))

theorem differentiable_rightEntireFunction (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (rightEntireFunction q) :=
  differentiable_entireRightSeries q hq

theorem eventually_leftEntireFunction_eq_rightEntireFunction
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ∀ᶠ a in 𝓝[≠] (0 : ℂ),
      leftEntireFunction q a = rightEntireFunction q a := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with a ha
  intro _ha0
  have haNorm : ‖a‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using ha
  have haq : ‖a * q‖ < 1 := by
    rw [norm_mul]
    calc
      ‖a‖ * ‖q‖ ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left hq.le (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ < 1 := haNorm
  have hlocal := correctedIdentity_local a q ⟨hq, haq⟩ hq0
  rw [correctedStatement] at hlocal
  rw [leftEntireFunction, rightEntireFunction,
    ← continuedRightSeries_eq_entireRightSeries a q hq]
  exact hlocal

theorem correctedIdentity_of_ne_zero (a q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) : correctedStatement a q := by
  have hleft : AnalyticOnNhd ℂ (leftEntireFunction q) Set.univ :=
    (differentiable_leftEntireFunction q hq).differentiableOn.analyticOnNhd
      isOpen_univ
  have hright : AnalyticOnNhd ℂ (rightEntireFunction q) Set.univ :=
    (differentiable_rightEntireFunction q hq).differentiableOn.analyticOnNhd
      isOpen_univ
  have hfun : leftEntireFunction q = rightEntireFunction q :=
    AnalyticOnNhd.eq_of_frequently_eq hleft hright
      (eventually_leftEntireFunction_eq_rightEntireFunction q hq hq0).frequently
  have ha := congrFun hfun a
  rw [leftEntireFunction, rightEntireFunction,
    ← continuedRightSeries_eq_entireRightSeries a q hq] at ha
  rw [correctedStatement]
  exact ha

@[simp] theorem firstLeftSeries_q_zero (a : ℂ) :
    firstLeftSeries a 0 = 0 := by
  rw [firstLeftSeries]
  have hzero : firstLeftTerm a 0 = fun _n : ℕ => 0 := by
    funext n
    simp [firstLeftTerm]
  rw [hzero]
  exact tsum_zero

@[simp] theorem secondLeftSeries_q_zero (a : ℂ) :
    secondLeftSeries a 0 = 1 := by
  rw [secondLeftSeries, tsum_eq_single 0]
  · simp [secondLeftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [secondLeftTerm, RNotesQseries.triangular_succ]

@[simp] theorem continuedRightSeries_q_zero (a : ℂ) :
    continuedRightSeries a 0 = 1 := by
  rw [continuedRightSeries, tsum_eq_single 0]
  · simp [continuedRightTerm, qPochhammerInfinity, qPochhammerFactor]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [continuedRightTerm, RNotesQseries.triangular_succ]

theorem correctedIdentity_q_zero (a : ℂ) : correctedStatement a 0 := by
  simp [correctedStatement, qPochhammerInfinity, qPochhammerFactor]

/-- The denominator-free form of Entry 1.7.1 on the full printed parameter
domain. -/
theorem correctedIdentity (a q : ℂ) (hq : chapterDomain q) :
    correctedStatement a q := by
  by_cases hq0 : q = 0
  · subst q
    exact correctedIdentity_q_zero a
  · exact correctedIdentity_of_ne_zero a q hq hq0

/-- On the regular locus, the infinite product cancels every finite
denominator in the printed right series. -/
theorem product_mul_literalRightSeries (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (-a * q) q * literalRightSeries a q =
      continuedRightSeries a q := by
  rw [literalRightSeries, continuedRightSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q) q hq n
  have handen := hden n
  have handen' : RNotes.Upstream.finiteQPoch (-(a * q)) q n ≠ 0 := by
    convert handen using 1; ring
  rw [hsplit]
  unfold literalRightTerm continuedRightTerm
  field_simp [handen']

/-- Wherever the source quotient is regular, the continuation recovers
Entry 1.7.1 exactly as printed. -/
theorem regularLocusIdentity (a q : ℂ) (hq : chapterDomain q)
    (hden : DenominatorAdmissible a q) : literalStatement a q := by
  have hcorrected := correctedIdentity a q hq
  rw [correctedStatement] at hcorrected
  have hright := product_mul_literalRightSeries a q hq hden
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hqproduct : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  rw [literalStatement]
  apply mul_left_cancel₀ hqproduct
  calc
    qPochhammerInfinity q (q ^ 2) *
          (firstLeftSeries a q + secondLeftSeries a q) =
        continuedRightSeries a q := hcorrected
    _ = qPochhammerInfinity (-a * q) q *
          literalRightSeries a q := hright.symm
    _ = qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity (-a * q) q /
            qPochhammerInfinity q (q ^ 2) * literalRightSeries a q) := by
      field_simp [hqproduct]

/-- This finite-prefix cancellation states the precise relationship between
the printed quotient and the denominator-free continuation. -/
theorem relationToSource (a q : ℂ) (hq : chapterDomain q)
    (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (-a * q) q * literalRightSeries a q =
      continuedRightSeries a q :=
  product_mul_literalRightSeries a q hq hden

end RNotes.PartII.Chapter01.Entry_1_7_1


