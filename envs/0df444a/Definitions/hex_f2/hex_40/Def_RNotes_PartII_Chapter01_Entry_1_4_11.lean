-- Prove2me | Definitions.hex_f2.hex_40.Def_RNotes_PartII_Chapter01_Entry_1_4_11
-- name    : RNotes_PartII_Chapter01_Entry_1_4_11
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:37:30.208108+00:00
-- url     : https://prove2.me/theorems/f240612d-6213-583d-803a-e6bc124f85fa
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_11
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_11` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_11 of the rnote repository at 163a232e.

import Definitions.hex_6d.hex_0e.Def_RNotes_PartII_Chapter01_Entry_1_4_10

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.11

Andrews--Berndt, Part II, printed page 19 (one-based chapter-PDF page 20),
formula (1.4.19), states

`sum n, q^(2*n) / (q;q)_n^2
  = (1 + 2 * sum n>=1, (-1)^n q^(n(n+1)/2)) / (q;q)_infinity^2`.

The book obtains the formula as a limiting specialization of the `h=1` Heine
transformation. The formal proof below deliberately records an elementary
alternative: finite-prefix factorization and Euler expansion produce an
absolutely summable double series. After the indices are interchanged, the
q-binomial theorem leaves two adjacent partial-theta terms. Their sum is the
false-theta numerator printed by the source. Thus the Lean theorem verifies
the printed identity, but does not certify the book's limiting derivation.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_11

open RNotes
open scoped Topology

/-! ## Source statement -/

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand on the left side of Entry 1.4.11. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n) / (RNotes.Upstream.finiteQPoch q q n) ^ 2

/-- The series on the left side of Entry 1.4.11. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- One partial-theta summand. -/
noncomputable def falseThetaTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n

/-- The tail beginning at index one in the printed false-theta numerator. -/
noncomputable def falseThetaTail (q : ℂ) : ℂ :=
  ∑' n : ℕ, falseThetaTerm q (n + 1)

/-- The numerator `1 + 2*sum_(n>=1) (-1)^n q^(n(n+1)/2)`. -/
noncomputable def rightNumerator (q : ℂ) : ℂ :=
  1 + 2 * falseThetaTail q

/-- Entry 1.4.11 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    rightNumerator q / (qPochhammerInfinity q q) ^ 2

/-- The denominator-cleared form of the source identity. -/
noncomputable def crossMultipliedStatement (q : ℂ) : Prop :=
  (qPochhammerInfinity q q) ^ 2 * leftSeries q = rightNumerator q

/-! ## The common double series -/

/-- The Euler/q-binomial double-series kernel for the argument `q^2`. -/
noncomputable def doubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm 0 q (q ^ 2) n *
    Entry_1_4_6.eulerParameterTerm q (-1) m * q ^ (n * m)

/-- A row is an Euler parameter series for `(q^(n+1);q)_infinity`. -/
theorem doubleTerm_eq_eulerRowTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      qBinomialTerm 0 q (q ^ 2) n *
        Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  have hpower : (-(q ^ n)) ^ m = (-1 : ℂ) ^ m * q ^ (n * m) := by
    rw [show -(q ^ n) = (-1 : ℂ) * q ^ n by ring, mul_pow, ← pow_mul]
  rw [hpower]
  ring

/-- A column is a q-binomial series with argument `q^(m+2)`. -/
theorem doubleTerm_eq_qBinomialColumnTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      Entry_1_4_6.eulerParameterTerm q (-1) m *
        qBinomialTerm 0 q (q ^ (m + 2)) n := by
  have hpower : (q ^ (m + 2)) ^ n = (q ^ 2) ^ n * q ^ (n * m) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  unfold doubleTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter, hpower]
  ring

/-- The common double series is absolutely summable. -/
theorem doubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm q)) := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hBinomial := qBinomialSeries_summable 0 q (q ^ 2) hq hq2
  have hEuler := Entry_1_4_8.eulerParameterSeries_summable q (-1) hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm 0 q (q ^ 2) p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) p.2‖) :=
    hBinomial.norm.mul_of_nonneg hEuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hqpow : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖qBinomialTerm 0 q (q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ * ‖q‖ ^ (n * m) ≤
        (‖qBinomialTerm 0 q (q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖) * 1 :=
      mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = ‖qBinomialTerm 0 q (q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ := by ring

/-! ## Row and column evaluations -/

/-- Euler's product formula evaluates each row. -/
theorem row_eq (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑' m : ℕ, doubleTerm q n m) =
      qBinomialTerm 0 q (q ^ 2) n *
        qPochhammerInfinity (q ^ (n + 1)) q := by
  calc
    (∑' m : ℕ, doubleTerm q n m) =
        ∑' m : ℕ,
          qBinomialTerm 0 q (q ^ 2) n *
            Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m :=
      tsum_congr (doubleTerm_eq_eulerRowTerm q n)
    _ = qBinomialTerm 0 q (q ^ 2) n *
          Entry_1_4_6.eulerParameterSeries q (-(q ^ n)) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 q (q ^ 2) n *
          qPochhammerInfinity (-(-(q ^ n)) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q (-(q ^ n)) hq]
    _ = qBinomialTerm 0 q (q ^ 2) n *
          qPochhammerInfinity (q ^ (n + 1)) q := by
      rw [show -(-(q ^ n)) * q = q ^ (n + 1) by
        rw [neg_neg, pow_succ']
        ring]

/-- A row is one product-weighted source-left summand. -/
theorem leftProductTerm_eq_row (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    qPochhammerInfinity q q * leftTerm q n =
      ∑' m : ℕ, doubleTerm q n m := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq n
  have hfinite := finiteEulerPochhammer_ne_zero q hq n
  rw [row_eq q hq n, hsplit]
  unfold leftTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter,
    show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  have hpow : (q ^ 2) ^ n = q ^ (2 * n) := by rw [← pow_mul]
  rw [hpow]
  field_simp [hfinite]

/-- The q-binomial theorem evaluates each column. -/
theorem column_eq (q : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm q n m) =
      Entry_1_4_6.eulerParameterTerm q (-1) m *
        qBinomialSeries 0 q (q ^ (m + 2)) := by
  calc
    (∑' n : ℕ, doubleTerm q n m) =
        ∑' n : ℕ,
          Entry_1_4_6.eulerParameterTerm q (-1) m *
            qBinomialTerm 0 q (q ^ (m + 2)) n :=
      tsum_congr fun n => doubleTerm_eq_qBinomialColumnTerm q n m
    _ = Entry_1_4_6.eulerParameterTerm q (-1) m *
          qBinomialSeries 0 q (q ^ (m + 2)) := by
      rw [qBinomialSeries, tsum_mul_left]

/-- The column residue before the adjacent partial-theta terms are combined. -/
noncomputable def columnResultTerm (q : ℂ) (m : ℕ) : ℂ :=
  falseThetaTerm q m * (1 - q ^ (m + 1))

/-- Multiplying a column by `(q;q)_infinity` leaves one finite Euler factor. -/
theorem productColumn_eq_columnResultTerm
    (q : ℂ) (hq : chapterDomain q) (m : ℕ) :
    qPochhammerInfinity q q * (∑' n : ℕ, doubleTerm q n m) =
      columnResultTerm q m := by
  have harg : ‖q ^ (m + 2)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hseries :=
    qBinomialTheorem_crossMultiplied 0 q (q ^ (m + 2)) hq harg
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq (m + 1)
  have hfinite := finiteEulerPochhammer_ne_zero q hq m
  rw [show q * q ^ (m + 1) = q ^ (m + 2) by
    rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
    ring] at hsplit
  rw [column_eq, hsplit, RNotes.Upstream.finiteQPoch_succ]
  unfold Entry_1_4_6.eulerParameterTerm columnResultTerm falseThetaTerm
  rw [show q * q ^ m = q ^ (m + 1) by rw [pow_succ']]
  simp only [zero_mul] at hseries
  have hzero : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzero] at hseries
  field_simp [hfinite]
  calc
    (1 - q ^ (m + 1)) *
          qPochhammerInfinity (q ^ (m + 2)) q *
          q ^ RNotesQseries.triangular m *
          qBinomialSeries 0 q (q ^ (m + 2)) =
        (1 - q ^ (m + 1)) * q ^ RNotesQseries.triangular m *
          (qPochhammerInfinity (q ^ (m + 2)) q *
            qBinomialSeries 0 q (q ^ (m + 2))) := by ring
    _ = (1 - q ^ (m + 1)) * q ^ RNotesQseries.triangular m := by
      rw [hseries]
      ring

/-! ## The false-theta numerator -/

/-- The finite residue is the sum of two adjacent partial-theta terms. -/
theorem columnResultTerm_eq_adjacent (q : ℂ) (m : ℕ) :
    columnResultTerm q m =
      falseThetaTerm q m + falseThetaTerm q (m + 1) := by
  have htri :
      q ^ RNotesQseries.triangular (m + 1) =
        q ^ RNotesQseries.triangular m * q ^ (m + 1) := by
    rw [RNotesQseries.triangular_succ, pow_add]
  unfold columnResultTerm falseThetaTerm
  rw [htri,
    show (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) * (-1 : ℂ) ^ m by rw [pow_succ'],
    show q ^ (m + 1) = q * q ^ m by rw [pow_succ']]
  ring

/-- The partial-theta series is absolutely summable. -/
theorem falseThetaSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (falseThetaTerm q) := by
  first | exact Entry_1_4_10.rightSeries_summable q hq
        | (have hsimpa_aux := Entry_1_4_10.rightSeries_summable q hq; simp [falseThetaTerm, Entry_1_4_10.rightTerm] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := Entry_1_4_10.rightSeries_summable q hq; simp [falseThetaTerm, Entry_1_4_10.rightTerm] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta falseThetaTerm; simpa [falseThetaTerm, Entry_1_4_10.rightTerm] using Entry_1_4_10.rightSeries_summable q hq)
        | (delta Entry_1_4_10.rightTerm; simpa [falseThetaTerm, Entry_1_4_10.rightTerm] using Entry_1_4_10.rightSeries_summable q hq)
        | simpa [falseThetaTerm, Entry_1_4_10.rightTerm] using Entry_1_4_10.rightSeries_summable q hq

/-- Summing adjacent terms produces the source's false-theta numerator. -/
theorem columnResultSeries_eq_rightNumerator (q : ℂ)
    (hq : chapterDomain q) :
    (∑' m : ℕ, columnResultTerm q m) = rightNumerator q := by
  have htheta := falseThetaSeries_summable q hq
  have htail : Summable (fun m : ℕ => falseThetaTerm q (m + 1)) :=
    (summable_nat_add_iff 1).2 htheta
  calc
    (∑' m : ℕ, columnResultTerm q m) =
        ∑' m : ℕ, (falseThetaTerm q m + falseThetaTerm q (m + 1)) :=
      tsum_congr (columnResultTerm_eq_adjacent q)
    _ = (∑' m : ℕ, falseThetaTerm q m) +
          ∑' m : ℕ, falseThetaTerm q (m + 1) :=
      htheta.tsum_add htail
    _ = (falseThetaTerm q 0 +
          ∑' m : ℕ, falseThetaTerm q (m + 1)) +
          ∑' m : ℕ, falseThetaTerm q (m + 1) := by
      rw [htheta.tsum_eq_zero_add]
    _ = rightNumerator q := by
      simp [falseThetaTerm, falseThetaTail, rightNumerator]
      ring

/-! ## Convergence and the source identity -/

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  have hrows := (doubleTerm_summable q hq).prod
  have hscaled :
      Summable (fun n : ℕ => qPochhammerInfinity q q * leftTerm q n) :=
    hrows.congr fun n => (leftProductTerm_eq_row q hq n).symm
  exact (summable_mul_left_iff (eulerPochhammerInfinity_ne_zero q hq)).mp hscaled

/-- The denominator-cleared identity follows by interchanging the two
indices of the common absolutely summable double series. -/
theorem crossMultiplied (q : ℂ) (hq : chapterDomain q) :
    crossMultipliedStatement q := by
  have hdouble := doubleTerm_summable q hq
  rw [crossMultipliedStatement, leftSeries]
  calc
    (qPochhammerInfinity q q) ^ 2 * (∑' n : ℕ, leftTerm q n) =
        qPochhammerInfinity q q *
          (∑' n : ℕ, qPochhammerInfinity q q * leftTerm q n) := by
      rw [tsum_mul_left]
      ring
    _ = qPochhammerInfinity q q *
          (∑' n : ℕ, ∑' m : ℕ, doubleTerm q n m) := by
      rw [tsum_congr (leftProductTerm_eq_row q hq)]
    _ = qPochhammerInfinity q q *
          (∑' m : ℕ, ∑' n : ℕ, doubleTerm q n m) := by
      rw [hdouble.tsum_comm]
    _ = ∑' m : ℕ,
          qPochhammerInfinity q q * (∑' n : ℕ, doubleTerm q n m) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ, columnResultTerm q m :=
      tsum_congr (productColumn_eq_columnResultTerm q hq)
    _ = rightNumerator q := columnResultSeries_eq_rightNumerator q hq

/-- The printed quotient and the denominator-cleared statement are
equivalent on the chapter domain. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    statement q ↔ crossMultipliedStatement q := by
  have hproduct : (qPochhammerInfinity q q) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (eulerPochhammerInfinity_ne_zero q hq)
  rw [statement, crossMultipliedStatement]
  constructor
  · intro h
    simpa [mul_comm] using (eq_div_iff hproduct).mp h
  · intro h
    apply (eq_div_iff hproduct).2
    simpa [mul_comm] using h

/-- Entry 1.4.11 on the chapter domain. -/
theorem identity (q : ℂ) (hq : chapterDomain q) :
    statement q :=
  (relationToSource q hq).2 (crossMultiplied q hq)

end RNotes.PartII.Chapter01.Entry_1_4_11


