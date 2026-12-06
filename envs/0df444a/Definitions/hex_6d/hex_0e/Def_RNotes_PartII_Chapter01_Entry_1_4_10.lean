-- Prove2me | Definitions.hex_6d.hex_0e.Def_RNotes_PartII_Chapter01_Entry_1_4_10
-- name    : RNotes_PartII_Chapter01_Entry_1_4_10
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:36:13.903085+00:00
-- url     : https://prove2.me/theorems/6d0e6353-cbaa-5bf2-8432-8a74271c320c
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_10
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_10` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_10 of the rnote repository at 163a232e.

import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.10

The source states

`sum n, q^n / (q;q)_n^2
  = (sum n, (-1)^n q^(n(n+1)/2)) / (q;q)_infinity^2`.

We prove its denominator-cleared form by expanding a shifted Euler product.
The resulting absolutely summable double series may be summed first by rows
or first by columns.  Finite-prefix factorization evaluates both orders and
leaves exactly the partial-theta series printed by the source.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_10

open RNotes
open scoped Topology

/-! ## Source statement -/

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand on the left side of Entry 1.4.10. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / (RNotes.Upstream.finiteQPoch q q n) ^ 2

/-- The series on the left side of Entry 1.4.10. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The partial-theta summand in the numerator on the right. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n

/-- The partial-theta series in the numerator on the right. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- Entry 1.4.10 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    rightSeries q / (qPochhammerInfinity q q) ^ 2

/-- The denominator-cleared form of the source identity. -/
noncomputable def crossMultipliedStatement (q : ℂ) : Prop :=
  (qPochhammerInfinity q q) ^ 2 * leftSeries q = rightSeries q

/-! ## The common double series -/

/-- The double-series kernel obtained by expanding the shifted Euler tail. -/
noncomputable def doubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm 0 q q n *
    Entry_1_4_6.eulerParameterTerm q (-1) m * q ^ (n * m)

/-- A row is an Euler parameter series for `(q^(n+1);q)_infinity`. -/
theorem doubleTerm_eq_eulerRowTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      qBinomialTerm 0 q q n *
        Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  have hpower : (-(q ^ n)) ^ m = (-1 : ℂ) ^ m * q ^ (n * m) := by
    rw [show -(q ^ n) = (-1 : ℂ) * q ^ n by ring, mul_pow, ← pow_mul]
  rw [hpower]
  ring

/-- A column is a q-binomial series with argument `q^(m+1)`. -/
theorem doubleTerm_eq_qBinomialColumnTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      Entry_1_4_6.eulerParameterTerm q (-1) m *
        qBinomialTerm 0 q (q ^ (m + 1)) n := by
  have hpower : (q ^ (m + 1)) ^ n = q ^ n * q ^ (n * m) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  unfold doubleTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter, hpower]
  ring

/-- The common double series is absolutely summable. -/
theorem doubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm q)) := by
  have hBinomial := qBinomialSeries_summable 0 q q hq hq
  have hEuler := Entry_1_4_8.eulerParameterSeries_summable q (-1) hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm 0 q q p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) p.2‖) :=
    hBinomial.norm.mul_of_nonneg hEuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hqpow : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖qBinomialTerm 0 q q n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ * ‖q‖ ^ (n * m) ≤
        (‖qBinomialTerm 0 q q n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖) * 1 :=
      mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = ‖qBinomialTerm 0 q q n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ := by ring

/-! ## Row and column evaluations -/

/-- Euler's product formula evaluates each row. -/
theorem row_eq (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑' m : ℕ, doubleTerm q n m) =
      qBinomialTerm 0 q q n *
        qPochhammerInfinity (q ^ (n + 1)) q := by
  calc
    (∑' m : ℕ, doubleTerm q n m) =
        ∑' m : ℕ,
          qBinomialTerm 0 q q n *
            Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m :=
      tsum_congr (doubleTerm_eq_eulerRowTerm q n)
    _ = qBinomialTerm 0 q q n *
          Entry_1_4_6.eulerParameterSeries q (-(q ^ n)) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 q q n *
          qPochhammerInfinity (-(-(q ^ n)) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q (-(q ^ n)) hq]
    _ = qBinomialTerm 0 q q n *
          qPochhammerInfinity (q ^ (n + 1)) q := by
      rw [show -(-(q ^ n)) * q = q ^ (n + 1) by
        rw [neg_neg, pow_succ']
        ring]

/-- Finite-prefix factorization identifies a row with one product-weighted
source-left summand. -/
theorem leftProductTerm_eq_row (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    qPochhammerInfinity q q * leftTerm q n =
      ∑' m : ℕ, doubleTerm q n m := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq n
  have hfinite := finiteEulerPochhammer_ne_zero q hq n
  rw [row_eq q hq n, hsplit]
  unfold leftTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter,
    show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  field_simp [hfinite]

/-- The q-binomial theorem evaluates each column. -/
theorem column_eq (q : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm q n m) =
      Entry_1_4_6.eulerParameterTerm q (-1) m *
        qBinomialSeries 0 q (q ^ (m + 1)) := by
  calc
    (∑' n : ℕ, doubleTerm q n m) =
        ∑' n : ℕ,
          Entry_1_4_6.eulerParameterTerm q (-1) m *
            qBinomialTerm 0 q (q ^ (m + 1)) n :=
      tsum_congr fun n => doubleTerm_eq_qBinomialColumnTerm q n m
    _ = Entry_1_4_6.eulerParameterTerm q (-1) m *
          qBinomialSeries 0 q (q ^ (m + 1)) := by
      rw [qBinomialSeries, tsum_mul_left]

/-- Multiplying a column by `(q;q)_infinity` cancels its finite prefix and
shifted tail, leaving the source-right partial-theta term. -/
theorem productColumn_eq_rightTerm (q : ℂ) (hq : chapterDomain q) (m : ℕ) :
    qPochhammerInfinity q q * (∑' n : ℕ, doubleTerm q n m) =
      rightTerm q m := by
  have harg : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hseries :=
    qBinomialTheorem_crossMultiplied 0 q (q ^ (m + 1)) hq harg
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq m
  have hfinite := finiteEulerPochhammer_ne_zero q hq m
  rw [show q * q ^ m = q ^ (m + 1) by rw [pow_succ']] at hsplit
  rw [column_eq, hsplit]
  unfold Entry_1_4_6.eulerParameterTerm rightTerm
  simp only [zero_mul] at hseries
  have hzero : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzero] at hseries
  field_simp [hfinite]
  calc
    qPochhammerInfinity (q ^ (m + 1)) q *
          q ^ RNotesQseries.triangular m *
          qBinomialSeries 0 q (q ^ (m + 1)) =
        q ^ RNotesQseries.triangular m *
          (qPochhammerInfinity (q ^ (m + 1)) q *
            qBinomialSeries 0 q (q ^ (m + 1))) := by ring
    _ = q ^ RNotesQseries.triangular m := by rw [hseries]; ring

/-! ## Convergence and the source identity -/

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  have hrows := (doubleTerm_summable q hq).prod
  have hscaled :
      Summable (fun n : ℕ => qPochhammerInfinity q q * leftTerm q n) :=
    hrows.congr fun n => (leftProductTerm_eq_row q hq n).symm
  exact (summable_mul_left_iff (eulerPochhammerInfinity_ne_zero q hq)).mp hscaled

/-- The partial-theta series on the source right is absolutely summable. -/
theorem rightSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (rightTerm q) := by
  have hcolumns :
      Summable (fun m : ℕ => ∑' n : ℕ, doubleTerm q n m) := by
    simpa [Function.comp_def] using
      (doubleTerm_summable q hq).prod_symm.prod
  have hscaled := hcolumns.mul_left (qPochhammerInfinity q q)
  exact hscaled.congr fun m => productColumn_eq_rightTerm q hq m

/-- The denominator-cleared identity follows by interchanging the two
indices of the common absolutely summable double series. -/
theorem crossMultiplied (q : ℂ) (hq : chapterDomain q) :
    crossMultipliedStatement q := by
  have hdouble := doubleTerm_summable q hq
  rw [crossMultipliedStatement, leftSeries, rightSeries]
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
    _ = ∑' m : ℕ, rightTerm q m :=
      tsum_congr (productColumn_eq_rightTerm q hq)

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

/-- Entry 1.4.10 on the chapter domain. -/
theorem identity (q : ℂ) (hq : chapterDomain q) :
    statement q :=
  (relationToSource q hq).2 (crossMultiplied q hq)

end RNotes.PartII.Chapter01.Entry_1_4_10


