-- Prove2me | Definitions.hex_cd.hex_e5.Def_RNotes_PartII_Chapter01_Entry_1_7_12
-- name    : RNotes_PartII_Chapter01_Entry_1_7_12
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:26:18.370736+00:00
-- url     : https://prove2.me/theorems/cde5bb4e-bc45-590e-91f0-a15984b7ed81
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_12
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_12` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_12 of the rnote repository at 10f18208.

import Definitions.hex_f6.hex_b6.Def_RNotes_PartII_Chapter01_Entry_1_7_11

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.12

Entry 1.7.12, notebook page 41 and printed page 37, states

    sum n>=0 (-1)^n (q;q^2)_n q^(n^2+2n) / (q^2;q^2)_n
      = psi(q^4) / f(q^3,q^5).

This is the companion Gollnitz--Gordon identity to Entry 1.7.11.  The source
sets `h=1`, replaces the base by `q^2`, takes `a=q^3/t`, `b=q`, `c=0` in
Heine's transformation, and lets `t` tend to zero.  We again realize the
endpoint directly as an absolutely summable double series.  Its rows give
the printed left side, while its columns give

    (q;q^2)_infinity^2 * sum n>=0 q^n/(q;q)_(2n+1).

Entry 1.7.6 already proves the auxiliary odd-denominator sum by an elementary
odd-index projection.  The final product identity is the same odd-residue
factorization proved for Entry 1.7.11, with the two theta factors exchanged.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_12

open RNotes
open scoped Topology

/-- The standing analytic domain in Part II, Chapter 1: the base `q` lies in
the open unit disk.  This single hypothesis supplies both convergence of the
q-series below and nonvanishing of every Euler denominator that occurs in the
printed formula. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The `n`th summand on the left of Entry 1.7.12.  The finite product uses
odd powers of `q`, the denominator uses even powers, and the exponent
`n^2+2n` distinguishes this odd-projection companion from Entry 1.7.11. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
      q ^ (n ^ 2 + 2 * n) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The analytic left side of the source identity, represented as the tsum of
`leftTerm`.  Its convergence is obtained from the absolutely summable Heine
endpoint kernel below, rather than assumed in the public statement. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The normalized mathematical content of Entry 1.7.12: its source series is
the quotient `psi(q^4) / f(q^3,q^5)`.  The separate theorem
`theta35_ne_zero` proves that this quotient has its ordinary analytic meaning
throughout `chapterDomain`. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    Entry_1_6_6.psi (q ^ 4) / ramanujanTheta (q ^ 3) (q ^ 5)

/-- Passing from `q` to the Heine base `q^2` preserves the open-unit-disk
condition.  This is the common convergence gateway for the Euler and
q-binomial evaluations of the endpoint kernel. -/
theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hq

/-! ## The finite Heine endpoint as a double series -/

/-- The polynomial endpoint of `(q^3/t;q^2)_n t^n` as `t -> 0`, written as
an Euler coefficient with base `q^2` and parameter `-q`.  This homogeneous
form is defined directly at the endpoint and, unlike Entry 1.7.11, introduces
no inverse of `q`. -/
noncomputable def endpointCoefficient (q : ℂ) (n : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q) n

/-- The two-index kernel obtained after expanding the zero-parameter
q-binomial factor in the finite Heine endpoint.  Summing in `m` first
recovers a source summand; summing in `n` first produces the odd-denominator
auxiliary series from equation (1.7.14). -/
noncomputable def endpointDoubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  endpointCoefficient q n * qBinomialTerm 0 (q ^ 2) q m *
    (q ^ 2) ^ (n * m)

/-- The homogeneous endpoint coefficient equals the explicit source factor
`(-1)^n q^(n^2+2n)/(q^2;q^2)_n`.  The proof is only exponent arithmetic;
this lemma is the bridge from the nonsingular Euler coordinate to the
coefficientwise `t -> 0` expression used by the book. -/
theorem endpointCoefficient_eq_source (q : ℂ) (n : ℕ) :
    endpointCoefficient q n =
      (-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * n) /
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  unfold endpointCoefficient Entry_1_4_6.eulerParameterTerm
  rw [neg_pow, show (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (2 * RNotesQseries.triangular n) by rw [← pow_mul]]
  have htri := RNotesQseries.two_mul_triangular n
  have hexponent :
      n + 2 * RNotesQseries.triangular n = n ^ 2 + 2 * n := by
    rw [htri]
    ring
  calc
    (-1 : ℂ) ^ n * q ^ n *
          q ^ (2 * RNotesQseries.triangular n) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n =
        (-1 : ℂ) ^ n *
          (q ^ n * q ^ (2 * RNotesQseries.triangular n)) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by ring
    _ = (-1 : ℂ) ^ n *
          q ^ (n + 2 * RNotesQseries.triangular n) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [pow_add]
    _ = (-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [hexponent]

set_option maxHeartbeats 800000

/-- The endpoint kernel is absolutely summable on `ℕ × ℕ`.  Euler's
quadratic-decay sequence and the convergent q-binomial sequence form a
separated product majorant, while the mixed factor `(q^2)^(n*m)` has norm at
most one.  This certificate is what licenses the row/column interchange in
`sourceTransformation`. -/
theorem endpointDoubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (endpointDoubleTerm q)) := by
  have hq2 := norm_sq_lt_one q hq
  have hfirst := Entry_1_4_8.eulerParameterSeries_summable
    (q ^ 2) (-q) hq2
  have hsecond := qBinomialSeries_summable 0 (q ^ 2) q hq2 hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖endpointCoefficient q p.1‖ *
          ‖qBinomialTerm 0 (q ^ 2) q p.2‖) :=
    hfirst.norm.mul_of_nonneg hsecond.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, endpointDoubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (endpointCoefficient q n))
        (norm_nonneg (qBinomialTerm 0 (q ^ 2) q m))))

set_option maxHeartbeats 200000

/-- For fixed endpoint index `n`, the mixed power can be absorbed into the
q-binomial variable, replacing `q` by `q*(q^2)^n`.  This algebraic
reassociation prepares each row for one application of the analytic
q-binomial theorem. -/
theorem endpointDoubleTerm_eq_row (q : ℂ) (n m : ℕ) :
    endpointDoubleTerm q n m =
      endpointCoefficient q n *
        qBinomialTerm 0 (q ^ 2) (q * (q ^ 2) ^ n) m := by
  unfold endpointDoubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Multiplying a row sum by `(q;q^2)_infinity` gives exactly the `n`th
source summand.  The q-binomial theorem evaluates the row, and splitting the
global product after `n` odd factors cancels its shifted product tail. -/
theorem endpointRow_product_eq_leftTerm
    (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) *
        (∑' m : ℕ, endpointDoubleTerm q n m) =
      leftTerm q n := by
  have hq2 := norm_sq_lt_one q hq
  let z : ℂ := q * (q ^ 2) ^ n
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_mul, norm_pow]
    have hp : ‖q ^ 2‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
    calc
      ‖q‖ * ‖q ^ 2‖ ^ n ≤ ‖q‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg q)
      _ = ‖q‖ := by ring
      _ < 1 := hq
  have hbinomial := qBinomialTheorem_crossMultiplied 0 (q ^ 2) z hq2 hz
  have hbinomial' :
      qPochhammerInfinity z (q ^ 2) *
          qBinomialSeries 0 (q ^ 2) z = 1 := by
    simpa [qPochhammerInfinity, qPochhammerFactor] using hbinomial
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q (q ^ 2) hq2 n
  have hrow :
      (∑' m : ℕ, endpointDoubleTerm q n m) =
        endpointCoefficient q n * qBinomialSeries 0 (q ^ 2) z := by
    rw [qBinomialSeries, ← tsum_mul_left]
    exact tsum_congr fun m => by
      simpa [z] using endpointDoubleTerm_eq_row q n m
  rw [hrow, hsplit, endpointCoefficient_eq_source q n]
  unfold leftTerm
  rw [show q * (q ^ 2) ^ n = z by rfl]
  calc
    RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          qPochhammerInfinity z (q ^ 2) *
          ((-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * n) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              qBinomialSeries 0 (q ^ 2) z) =
        (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
            q ^ (n ^ 2 + 2 * n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            (qPochhammerInfinity z (q ^ 2) *
              qBinomialSeries 0 (q ^ 2) z) := by ring
    _ = (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          q ^ (n ^ 2 + 2 * n) /
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [hbinomial', mul_one]

/-- For fixed q-binomial index `m`, the mixed power shifts the Euler parameter
from `-q` to `-q*(q^2)^m`.  This is the columnwise counterpart of
`endpointDoubleTerm_eq_row` and exposes an infinite product beginning at the
odd exponent `2m+3`. -/
theorem endpointDoubleTerm_eq_column (q : ℂ) (n m : ℕ) :
    endpointDoubleTerm q n m =
      qBinomialTerm 0 (q ^ 2) q m *
        Entry_1_4_6.eulerParameterTerm (q ^ 2)
          ((-q) * (q ^ 2) ^ m) n := by
  unfold endpointDoubleTerm endpointCoefficient qBinomialTerm
    Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Euler's product theorem sums a column to the shifted odd product
`(q^(2m+3);q^2)_infinity`, multiplied by its fixed q-binomial coefficient.
This is the analytic evaluation that will be converted into an
odd-denominator summand by finite-prefix factorization. -/
theorem endpointColumn_eq (q : ℂ) (m : ℕ) (hq : chapterDomain q) :
    (∑' n : ℕ, endpointDoubleTerm q n m) =
      qBinomialTerm 0 (q ^ 2) q m *
        qPochhammerInfinity (q ^ 3 * (q ^ 2) ^ m) (q ^ 2) := by
  have hq2 := norm_sq_lt_one q hq
  have hparameter :
      -(((-q) * (q ^ 2) ^ m)) * (q ^ 2) =
        q ^ 3 * (q ^ 2) ^ m := by ring
  calc
    (∑' n : ℕ, endpointDoubleTerm q n m) =
        ∑' n : ℕ, qBinomialTerm 0 (q ^ 2) q m *
          Entry_1_4_6.eulerParameterTerm (q ^ 2)
            ((-q) * (q ^ 2) ^ m) n :=
      tsum_congr (endpointDoubleTerm_eq_column q · m)
    _ = qBinomialTerm 0 (q ^ 2) q m *
        Entry_1_4_6.eulerParameterSeries (q ^ 2)
          ((-q) * (q ^ 2) ^ m) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 (q ^ 2) q m *
        qPochhammerInfinity
          (-(((-q) * (q ^ 2) ^ m)) * (q ^ 2)) (q ^ 2) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) (((-q) * (q ^ 2) ^ m)) hq2]
    _ = qBinomialTerm 0 (q ^ 2) q m *
        qPochhammerInfinity (q ^ 3 * (q ^ 2) ^ m) (q ^ 2) := by
      rw [hparameter]

/-- The first `2m+1` Euler factors split into `m+1` odd factors and `m` even
factors.  This finite parity factorization is precisely what converts the
column denominator into `(q;q)_(2m+1)`, the denominator appearing in
equation (1.7.14). -/
theorem finite_euler_odd_length (q : ℂ) (m : ℕ) :
    RNotes.Upstream.finiteQPoch q q (2 * m + 1) =
      RNotes.Upstream.finiteQPoch q (q ^ 2) (m + 1) *
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m := by
  rw [RNotes.Upstream.finiteQPoch_succ,
    Entry_1_4_2.finite_euler_even_odd,
    RNotes.Upstream.finiteQPoch_succ]
  have hpow : q ^ (2 * m) = (q ^ 2) ^ m := by rw [← pow_mul]
  rw [hpow]
  ring

/-- After the odd/even finite factorization, a complete column is
`(q;q^2)_infinity` times the `m`th summand of equation (1.7.14).  The proof
cancels the nonzero odd and even prefixes and is the exact bridge from the
Heine endpoint kernel to Entry 1.7.6's odd-index projection theorem. -/
theorem endpointColumn_eq_oddDenominatorTerm
    (q : ℂ) (m : ℕ) (hq : chapterDomain q) :
    (∑' n : ℕ, endpointDoubleTerm q n m) =
      qPochhammerInfinity q (q ^ 2) *
        Entry_1_7_6.oddDenominatorTerm q m := by
  have hq2 := norm_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q (q ^ 2) hq2 (m + 1)
  have hOdd := Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) hq hq2 (m + 1)
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 m
  have htail : q * (q ^ 2) ^ (m + 1) = q ^ 3 * (q ^ 2) ^ m := by
    rw [pow_succ]
    ring
  rw [endpointColumn_eq q m hq, hsplit]
  unfold qBinomialTerm qBinomialCoefficient
    Entry_1_7_6.oddDenominatorTerm
  rw [Entry_1_3_2.finiteQPoch_zero_parameter,
    finite_euler_odd_length, htail]
  field_simp [hOdd, hEuler]

/-- The source's limiting Heine transformation, proved without substituting
into a singular parameter.  Absolute summability permits Fubini: row
evaluation gives `leftSeries`, while column evaluation gives
`(q;q^2)_infinity^2` times the odd-denominator series.  This theorem is the
main analytic bridge from the finite endpoint mechanism to the printed
identity. -/
theorem sourceTransformation (q : ℂ) (hq : chapterDomain q) :
    leftSeries q =
      qPochhammerInfinity q (q ^ 2) ^ 2 *
        Entry_1_7_6.oddDenominatorSeries q := by
  have hdouble := endpointDoubleTerm_summable q hq
  calc
    leftSeries q =
        ∑' n : ℕ, qPochhammerInfinity q (q ^ 2) *
          (∑' m : ℕ, endpointDoubleTerm q n m) := by
      rw [leftSeries]
      exact tsum_congr fun n => (endpointRow_product_eq_leftTerm q n hq).symm
    _ = qPochhammerInfinity q (q ^ 2) *
        (∑' n : ℕ, ∑' m : ℕ, endpointDoubleTerm q n m) := by
      rw [tsum_mul_left]
    _ = qPochhammerInfinity q (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ, endpointDoubleTerm q n m) := by
      rw [hdouble.tsum_comm]
    _ = qPochhammerInfinity q (q ^ 2) *
        (∑' m : ℕ, qPochhammerInfinity q (q ^ 2) *
          Entry_1_7_6.oddDenominatorTerm q m) := by
      congr 1
      exact tsum_congr fun m => endpointColumn_eq_oddDenominatorTerm q m hq
    _ = qPochhammerInfinity q (q ^ 2) ^ 2 *
        Entry_1_7_6.oddDenominatorSeries q := by
      rw [Entry_1_7_6.oddDenominatorSeries, tsum_mul_left]
      ring

/-! ## Product simplification and the printed identity -/

/-- The final product normalization for Entry 1.7.12.  Entry 1.7.11 already
proved that the two theta products enumerate all four odd residue classes
modulo eight; commutativity exchanges their order, and Gauss's product then
identifies the result with `(q;q)_infinity*psi(q^4)`.  Reusing this theorem
keeps the shared Göllnitz--Gordon product mechanism explicit. -/
theorem final_product_bridge (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q ^ 2) ^ 2 *
        ramanujanTheta q (q ^ 7) *
          ramanujanTheta (q ^ 3) (q ^ 5) =
      qPochhammerInfinity q q * Entry_1_6_6.psi (q ^ 4) := by
  have hq11 : Entry_1_7_11.chapterDomain q := by
    simpa [chapterDomain, Entry_1_7_11.chapterDomain] using hq
  calc
    qPochhammerInfinity q (q ^ 2) ^ 2 *
          ramanujanTheta q (q ^ 7) *
            ramanujanTheta (q ^ 3) (q ^ 5) =
        qPochhammerInfinity q (q ^ 2) ^ 2 *
          ramanujanTheta (q ^ 3) (q ^ 5) *
            ramanujanTheta q (q ^ 7) := by ring
    _ = qPochhammerInfinity q q * Entry_1_6_6.psi (q ^ 4) :=
      Entry_1_7_11.final_product_bridge q hq11 hq0

/-- At the degenerate base `q=0`, the zeroth source summand is one and every
positive-index summand vanishes because its exponent is positive.  This
separate endpoint closes the branch not requiring any product cancellation. -/
theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hsquare : 0 < n ^ 2 := pow_pos hnpos 2
    have hexponent : 0 < n ^ 2 + 2 * n := by omega
    have hpow : (0 : ℂ) ^ (n ^ 2 + 2 * n) = 0 :=
      zero_pow (Nat.ne_of_gt hexponent)
    unfold leftTerm
    rw [hpow]
    ring

/-- The theta denominator `f(q^3,q^5)` is nonzero on the chapter disk.  Away
from `q=0`, Jacobi's product writes it as three q-Pochhammer products whose
parameters lie strictly inside the base-`q^8` disk; the zero base is checked
directly.  This theorem justifies the final passage from a cross-multiplied
identity to the printed quotient. -/
theorem theta35_ne_zero (q : ℂ) (hq : chapterDomain q) :
    ramanujanTheta (q ^ 3) (q ^ 5) ≠ 0 := by
  by_cases hq0 : q = 0
  · subst q
    rw [show (0 : ℂ) ^ 3 = 0 by norm_num,
      show (0 : ℂ) ^ 5 = 0 by norm_num, ramanujanTheta_right_zero]
    norm_num
  · have hq8 : ‖q ^ 8‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq11 : Entry_1_7_11.chapterDomain q := by
      simpa [chapterDomain, Entry_1_7_11.chapterDomain] using hq
    rw [Entry_1_7_11.theta35_eq_product q hq11 hq0]
    exact mul_ne_zero
      (mul_ne_zero
        (qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-q ^ 3) (q ^ 8) (by
            rw [norm_neg, norm_pow]
            exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) hq8)
        (qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-q ^ 5) (q ^ 8) (by
            rw [norm_neg, norm_pow]
            exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) hq8))
      (eulerPochhammerInfinity_ne_zero (q ^ 8) hq8)

/-- A source-fidelity certificate for Entry 1.7.12.  Its three conjuncts
record, in source order, the direct finite Heine endpoint, equation (1.7.14)
from Entry 1.7.6, and the modulo-eight product simplification.  The formal
route departs from the printed proof only at the `t -> 0` step: it replaces
the informal limiting substitution by the absolutely summable endpoint
kernel proved above. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    leftSeries q =
        qPochhammerInfinity q (q ^ 2) ^ 2 *
          Entry_1_7_6.oddDenominatorSeries q ∧
      qPochhammerInfinity q q *
          Entry_1_7_6.oddDenominatorSeries q =
        ramanujanTheta q (q ^ 7) ∧
      qPochhammerInfinity q (q ^ 2) ^ 2 *
          ramanujanTheta q (q ^ 7) *
            ramanujanTheta (q ^ 3) (q ^ 5) =
        qPochhammerInfinity q q * Entry_1_6_6.psi (q ^ 4) := by
  exact ⟨sourceTransformation q hq,
    Entry_1_7_6.oddDenominatorIdentity q hq,
    final_product_bridge q hq hq0⟩

/-- Entry 1.7.12 on the full chapter domain.  For nonzero `q`, the proof
combines the endpoint transformation, the odd-index projection, and the
residue-class product bridge, then cancels the proved-nonzero theta
denominator.  The zero base is evaluated separately, so the result matches
the printed quotient without a hidden exceptional parameter. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    rw [statement, leftSeries_zero,
      show (0 : ℂ) ^ 4 = 0 by norm_num,
      show (0 : ℂ) ^ 3 = 0 by norm_num,
      show (0 : ℂ) ^ 5 = 0 by norm_num,
      Entry_1_6_6.psi_eq_gaussProduct 0
        (by norm_num [Entry_1_6_6.chapterDomain]),
      ramanujanTheta_right_zero]
    simp [qPochhammerInfinity, qPochhammerFactor]
  · have hsource := sourceTransformation q hq
    have haux := Entry_1_7_6.oddDenominatorIdentity q hq
    have hbridge := final_product_bridge q hq hq0
    have heuler0 := eulerPochhammerInfinity_ne_zero q hq
    have hcross :
        leftSeries q * ramanujanTheta (q ^ 3) (q ^ 5) =
          Entry_1_6_6.psi (q ^ 4) := by
      apply mul_left_cancel₀ heuler0
      calc
        qPochhammerInfinity q q *
              (leftSeries q * ramanujanTheta (q ^ 3) (q ^ 5)) =
            qPochhammerInfinity q (q ^ 2) ^ 2 *
              (qPochhammerInfinity q q *
                Entry_1_7_6.oddDenominatorSeries q) *
                  ramanujanTheta (q ^ 3) (q ^ 5) := by
          rw [hsource]
          ring
        _ = qPochhammerInfinity q (q ^ 2) ^ 2 *
              ramanujanTheta q (q ^ 7) *
                ramanujanTheta (q ^ 3) (q ^ 5) := by rw [haux]
        _ = qPochhammerInfinity q q * Entry_1_6_6.psi (q ^ 4) :=
          hbridge
    rw [statement]
    exact (eq_div_iff (theta35_ne_zero q hq)).2 hcross

end RNotes.PartII.Chapter01.Entry_1_7_12


