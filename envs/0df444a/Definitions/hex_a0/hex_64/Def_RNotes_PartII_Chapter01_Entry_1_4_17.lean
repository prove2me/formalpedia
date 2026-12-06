-- Prove2me | Definitions.hex_a0.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_4_17
-- name    : RNotes_PartII_Chapter01_Entry_1_4_17
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:52:35.306248+00:00
-- url     : https://prove2.me/theorems/a0644354-67d1-5a99-bd6e-cc7456a6177e
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_17
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_17` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_17 of the rnote repository at 163a232e.

import Definitions.hex_d9.hex_47.Def_RNotes_PartII_Chapter01_Entry_1_4_16

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.17

Andrews--Berndt, Part II, Entry 1.4.17, printed page 22 (one-based chapter
PDF page 18), states that for each positive integer `h`,

    (-a*q;q)∞ ∑ m≥0 b^m q^(m(m+1)/2)
      / ((q;q)_m (-a*q;q)_(h*m))

is symmetric in `a` and `b`.  The source cancels the finite denominator
against the outside product, expands the remaining tail by the q-binomial
theorem, and obtains the manifestly symmetric double series

    ∑ m,j≥0 b^m a^j q^(triangular m + triangular j + h*m*j)
      / ((q;q)_m (q;q)_j).

There is a genuine domain omission in the printed statement: for arbitrary
`a`, the finite product `(-a*q;q)_(h*m)` can vanish.  We therefore separate
the literal expression on its regular locus from the denominator-free
continuation obtained by cancelling each finite prefix.  The continuation is
symmetric for all complex `a,b`; on the regular locus it agrees exactly with
the printed expression.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_17

open RNotes

/-! ## Literal and continued formulations -/

/-- The chapter-wide base condition and the entry's positive-integer
hypothesis. -/
def printedDomain (h : ℕ) (q : ℂ) : Prop :=
  0 < h ∧ ‖q‖ < 1

/-- Every finite denominator `(-a*q;q)_(h*m)` in the printed series is
nonzero. -/
def DenominatorAdmissible (a q : ℂ) (h : ℕ) : Prop :=
  ∀ m : ℕ, RNotes.Upstream.finiteQPoch (-a * q) q (h * m) ≠ 0

/-- The quotient summand printed inside the outside product. -/
noncomputable def literalTerm (a b q : ℂ) (h m : ℕ) : ℂ :=
  b ^ m * q ^ RNotesQseries.triangular m /
    (RNotes.Upstream.finiteQPoch q q m *
      RNotes.Upstream.finiteQPoch (-a * q) q (h * m))

/-- The literal inner series. -/
noncomputable def literalSeries (a b q : ℂ) (h : ℕ) : ℂ :=
  ∑' m : ℕ, literalTerm a b q h m

/-- The whole product-times-series expression displayed by the source. -/
noncomputable def literalExpression (a b q : ℂ) (h : ℕ) : ℂ :=
  qPochhammerInfinity (-a * q) q * literalSeries a b q h

/-- The source's symmetry claim, interpreted on the regular locus. -/
noncomputable def literalStatement (a b q : ℂ) (h : ℕ) : Prop :=
  literalExpression a b q h = literalExpression b a q h

/-- Cancelling the first `h*m` factors leaves this shifted product tail.
Unlike the printed quotient, this term is defined for every complex `a`. -/
noncomputable def continuedTerm (a b q : ℂ) (h m : ℕ) : ℂ :=
  qPochhammerInfinity (-a * q ^ (h * m + 1)) q *
    b ^ m * q ^ RNotesQseries.triangular m /
      RNotes.Upstream.finiteQPoch q q m

/-- The denominator-free continuation of the printed expression. -/
noncomputable def continuedSeries (a b q : ℂ) (h : ℕ) : ℂ :=
  ∑' m : ℕ, continuedTerm a b q h m

/-- Symmetry of the denominator-free continuation. -/
noncomputable def correctedStatement (a b q : ℂ) (h : ℕ) : Prop :=
  continuedSeries a b q h = continuedSeries b a q h

/-! ## Source-domain audit -/

/-- The printed hypotheses allow a zero finite denominator.  At `h=1`,
`q=1/2`, and `a=-2`, the first nontrivial denominator is `(1;q)_1=0`. -/
theorem printedDomain_not_denominatorAdmissible :
    ∃ a q : ℂ, ∃ h : ℕ,
      printedDomain h q ∧ ¬ DenominatorAdmissible a q h := by
  refine ⟨-2, (1 / 2 : ℂ), 1, ?_, ?_⟩
  · norm_num [printedDomain, Complex.norm_real]
  · intro hden
    have hbad := hden 1
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## The symmetric double series -/

/-- The common double-series kernel in the source proof. -/
noncomputable def doubleTerm (a b q : ℂ) (h m j : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm q b m *
    Entry_1_4_6.eulerParameterTerm q a j * q ^ (h * m * j)

/-- Moving the cross power into Euler's parameter identifies a row. -/
theorem doubleTerm_eq_rowTerm (a b q : ℂ) (h m j : ℕ) :
    doubleTerm a b q h m j =
      Entry_1_4_6.eulerParameterTerm q b m *
        Entry_1_4_6.eulerParameterTerm q (a * q ^ (h * m)) j := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- The kernel is invariant under simultaneously swapping the parameters
and the two summation indices. -/
theorem doubleTerm_swap (a b q : ℂ) (h m j : ℕ) :
    doubleTerm a b q h m j = doubleTerm b a q h j m := by
  unfold doubleTerm
  congr 1
  · ring
  · congr 1
    ring_nf

/-- Quadratic Euler decay makes the double series absolutely summable for
arbitrary complex `a,b`. -/
theorem doubleTerm_summable (a b q : ℂ) (h : ℕ)
    (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (doubleTerm a b q h)) := by
  have hb := Entry_1_4_8.eulerParameterSeries_summable q b hq
  have ha := Entry_1_4_8.eulerParameterSeries_summable q a hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖Entry_1_4_6.eulerParameterTerm q b p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm q a p.2‖) :=
    hb.norm.mul_of_nonneg ha.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨m, j⟩
  have hcross : ‖q‖ ^ (h * m * j) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [Function.uncurry_apply_pair, doubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q b m))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q a j))))

/-! ## Row evaluation and the removable continuation -/

/-- Euler's product formula evaluates the `m`th row as the shifted product
tail occurring in `continuedTerm`. -/
theorem row_eq (a b q : ℂ) (h m : ℕ) (hq : ‖q‖ < 1) :
    (∑' j : ℕ, doubleTerm a b q h m j) =
      Entry_1_4_6.eulerParameterTerm q b m *
        qPochhammerInfinity (-a * q ^ (h * m + 1)) q := by
  calc
    (∑' j : ℕ, doubleTerm a b q h m j) =
        ∑' j : ℕ,
          Entry_1_4_6.eulerParameterTerm q b m *
            Entry_1_4_6.eulerParameterTerm q (a * q ^ (h * m)) j :=
      tsum_congr (doubleTerm_eq_rowTerm a b q h m)
    _ = Entry_1_4_6.eulerParameterTerm q b m *
          Entry_1_4_6.eulerParameterSeries q (a * q ^ (h * m)) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_4_6.eulerParameterTerm q b m *
          qPochhammerInfinity (-(a * q ^ (h * m)) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (a * q ^ (h * m)) hq]
    _ = Entry_1_4_6.eulerParameterTerm q b m *
          qPochhammerInfinity (-a * q ^ (h * m + 1)) q := by
      congr 2
      rw [pow_succ]
      ring

/-- A continued summand is exactly the sum of one row. -/
theorem continuedTerm_eq_row (a b q : ℂ) (h m : ℕ)
    (hq : ‖q‖ < 1) :
    continuedTerm a b q h m = ∑' j : ℕ, doubleTerm a b q h m j := by
  rw [row_eq a b q h m hq]
  unfold continuedTerm Entry_1_4_6.eulerParameterTerm
  ring

/-- The continued series is the iterated sum of the manifestly symmetric
double series. -/
theorem continuedSeries_eq_double (a b q : ℂ) (h : ℕ)
    (hq : ‖q‖ < 1) :
    continuedSeries a b q h =
      ∑' m : ℕ, ∑' j : ℕ, doubleTerm a b q h m j := by
  rw [continuedSeries]
  exact tsum_congr fun m => continuedTerm_eq_row a b q h m hq

/-- The denominator-free continuation is symmetric for all complex
parameters.  This is the mathematically corrected form of Entry 1.4.17. -/
theorem correctedSymmetry (a b q : ℂ) (h : ℕ)
    (hdomain : printedDomain h q) :
    correctedStatement a b q h := by
  have hdouble := doubleTerm_summable a b q h hdomain.2
  rw [correctedStatement,
    continuedSeries_eq_double a b q h hdomain.2,
    continuedSeries_eq_double b a q h hdomain.2]
  calc
    (∑' m : ℕ, ∑' j : ℕ, doubleTerm a b q h m j) =
        ∑' j : ℕ, ∑' m : ℕ, doubleTerm a b q h m j :=
      hdouble.tsum_comm.symm
    _ = ∑' j : ℕ, ∑' m : ℕ, doubleTerm b a q h j m := by
      apply tsum_congr
      intro j
      exact tsum_congr fun m => doubleTerm_swap a b q h m j

/-! ## Recovery of the literal source expression -/

/-- On the regular locus, finite-prefix factorization cancels one printed
denominator and produces the corresponding continued term. -/
theorem sourceProduct_mul_literalTerm (a b q : ℂ) (h m : ℕ)
    (hdomain : printedDomain h q)
    (hden : DenominatorAdmissible a q h) :
    qPochhammerInfinity (-a * q) q * literalTerm a b q h m =
      continuedTerm a b q h m := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q) q hdomain.2 (h * m)
  have hparameter : (-a * q) * q ^ (h * m) =
      -a * q ^ (h * m + 1) := by
    rw [pow_succ]
    ring
  rw [hparameter] at hsplit
  have hEuler := finiteEulerPochhammer_ne_zero q hdomain.2 m
  have hdenm :
      RNotes.Upstream.finiteQPoch (-(a * q)) q (h * m) ≠ 0 := by
    convert hden m using 1 <;> (try rfl)
    ring_nf
  rw [hsplit]
  unfold literalTerm continuedTerm
  field_simp [hdenm, hEuler]

/-- On the regular locus, the printed product-times-series is exactly its
denominator-free continuation. -/
theorem relationToSource (a b q : ℂ) (h : ℕ)
    (hdomain : printedDomain h q)
    (hden : DenominatorAdmissible a q h) :
    literalExpression a b q h = continuedSeries a b q h := by
  rw [literalExpression, literalSeries, continuedSeries, ← tsum_mul_left]
  exact tsum_congr fun m =>
    sourceProduct_mul_literalTerm a b q h m hdomain hden

/-- The literal symmetry statement holds when both displayed denominator
families are regular. -/
theorem regularLocusSymmetry (a b q : ℂ) (h : ℕ)
    (hdomain : printedDomain h q)
    (hdenA : DenominatorAdmissible a q h)
    (hdenB : DenominatorAdmissible b q h) :
    literalStatement a b q h := by
  rw [literalStatement,
    relationToSource a b q h hdomain hdenA,
    relationToSource b a q h hdomain hdenB]
  exact correctedSymmetry a b q h hdomain

end RNotes.PartII.Chapter01.Entry_1_4_17


