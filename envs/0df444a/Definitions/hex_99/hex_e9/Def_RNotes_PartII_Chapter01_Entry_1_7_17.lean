-- Prove2me | Definitions.hex_99.hex_e9.Def_RNotes_PartII_Chapter01_Entry_1_7_17
-- name    : RNotes_PartII_Chapter01_Entry_1_7_17
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:22:10.252069+00:00
-- url     : https://prove2.me/theorems/99e92430-dcf8-571e-ae7f-f9aa6a43fcef
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_17
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_17` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_17 of the rnote repository at ff7e780a.

import Definitions.hex_d2.hex_8d.Def_RNotes_PartII_Chapter01_Entry_1_7_16

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 1.7.17

Entry 1.7.17, notebook page 57 and printed page 40, defines

    phi(a) = sum n>=0 a^n q^(n(n+1)/2)/(q^2;q^2)_n

and asserts

    phi(a) phi(b)
      = sum n>=0 q^(n(n+1)/2)/(q^2;q^2)_n
          product r<n, (a + b*q^(n-1-2*r)).

The source proof is the one-line specialization `x=y=q` of Entry 1.7.16.
We formalize exactly that route.  The product as printed contains negative
powers of `q` in its later factors, although the outside triangular power
cancels them in the product as a whole.  The primary Lean statement therefore
uses the equivalent homogeneous product

    product r<n, (a*q^(r+1) + b*q^(n-r)),

which is defined also at `q=0`.  A separate theorem proves agreement with the
printed centered product when `q` is nonzero.  Analytic convergence follows
from the corrected Entry 1.7.16 theorem under the chapter condition `|q|<1`.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_17

open RNotes
open scoped BigOperators

/-! ## Source series and the homogeneous right-hand side -/

/-- The Chapter 1 unit-disk condition on the base `q`.  After the
specialization `x=y=q`, it supplies both separate convergence assumptions
required by the corrected theorem for Entry 1.7.16. -/
def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

/-- The `n`th coefficient in the one-parameter function `phi(a)` printed in
Entry 1.7.17.  Its denominator has base `q^2` and its numerator has the
forward triangular exponent. -/
noncomputable def phiTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The analytic function `phi(a)` introduced by the entry, interpreted as
the sum of `phiTerm` on the chapter disk. -/
noncomputable def phi (a q : ℂ) : ℂ :=
  ∑' n : ℕ, phiTerm a q n

/-- The denominator-free homogeneous numerator obtained by setting `x=y=q`
in Entry 1.7.16.  It is the polynomial continuation of the printed product
times its outside triangular power. -/
noncomputable def homogeneousProduct (a b q : ℂ) (n : ℕ) : ℂ :=
  ∏ r ∈ Finset.range n,
    (a * q ^ (r + 1) + b * q ^ (n - r))

/-- The `n`th summand of the homogeneous right-hand series.  Unlike the
factor-by-factor centered notation in the book, this quotient is meaningful
at `q=0`. -/
noncomputable def rightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  homogeneousProduct a b q n /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The homogeneous analytic right-hand side of Entry 1.7.17. -/
noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b q n

/-- Entry 1.7.17 after removing the apparent negative powers from each
finite numerator.  This is the source equality with its removable value at
`q=0` included. -/
noncomputable def statement (a b q : ℂ) : Prop :=
  phi a q * phi b q = rightSeries a b q

/-! ## Exact specialization of Entry 1.7.16 -/

/-- The specialized phi coefficient is definitionally the Entry 1.7.16
coefficient after the elementary base identity `q*q=q^2` is normalized. -/
theorem phiTerm_eq_entry_1_7_16 (a q : ℂ) (n : ℕ) :
    phiTerm a q n = Entry_1_7_16.phiTerm a q q n := by
  simp [phiTerm, Entry_1_7_16.phiTerm, Entry_1_7_16.base, pow_two]

/-- The one-parameter phi series is the `x=y=q` specialization of the
three-parameter phi series from Entry 1.7.16.  The proof is termwise and does
not require a new convergence argument. -/
theorem phi_eq_entry_1_7_16 (a q : ℂ) :
    phi a q = Entry_1_7_16.phi a q q := by
  rw [phi, Entry_1_7_16.phi]
  exact tsum_congr fun n => phiTerm_eq_entry_1_7_16 a q n

/-- The homogeneous finite numerator is exactly the source product from
Entry 1.7.16 at `x=y=q`.  This records the algebraic content of the book's
one-line specialization. -/
theorem homogeneousProduct_eq_entry_1_7_16
    (a b q : ℂ) (n : ℕ) :
    homogeneousProduct a b q n =
      Entry_1_7_16.sourceProduct a b q q n := by
  rfl

/-- Each homogeneous right summand is the corresponding specialized
Entry 1.7.16 summand; only `q*q` versus `q^2` requires normalization. -/
theorem rightTerm_eq_entry_1_7_16 (a b q : ℂ) (n : ℕ) :
    rightTerm a b q n = Entry_1_7_16.rightTerm a b q q n := by
  simp [rightTerm, homogeneousProduct_eq_entry_1_7_16,
    Entry_1_7_16.rightTerm, Entry_1_7_16.base, pow_two]

/-- The entire homogeneous right side is the `x=y=q` specialization of the
right side of Entry 1.7.16. -/
theorem rightSeries_eq_entry_1_7_16 (a b q : ℂ) :
    rightSeries a b q = Entry_1_7_16.rightSeries a b q q := by
  rw [rightSeries, Entry_1_7_16.rightSeries]
  exact tsum_congr fun n => rightTerm_eq_entry_1_7_16 a b q n

/-! ## Relation to the centered product printed by the book

The factor with index `r` is printed as `a+b*q^(n-1-2*r)`.  To avoid an
integer exponent in the definition, we write it equivalently as
`a+b*q^(n-r)/q^(r+1)`.  The equivalence is used only when `q` is nonzero;
multiplying all denominators by the outside triangular power produces the
homogeneous product above.
-/

/-- The printed centered finite product, with its possibly negative power
represented as a quotient of natural powers.  For successive `r`, its
exponents are `n-1,n-3,...,1-n`. -/
noncomputable def printedProduct (a b q : ℂ) (n : ℕ) : ℂ :=
  ∏ r ∈ Finset.range n,
    (a + b * q ^ (n - r) / q ^ (r + 1))

/-- The `n`th summand in the factor-by-factor notation printed by the source.
It is read literally only for `q≠0`; the homogeneous summand is its removable
extension. -/
noncomputable def printedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  printedProduct a b q n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The source's right-hand series in centered-factor notation. -/
noncomputable def printedRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, printedRightTerm a b q n

/-- The literal centered-product equality, separated from the homogeneous
statement so that its nonzero-base requirement remains explicit. -/
noncomputable def printedStatement (a b q : ℂ) : Prop :=
  phi a q * phi b q = printedRightSeries a b q

/-- The forward triangular power is the product of the powers factored from
the `n` centered factors: `q^(1+...+n)=product_(r<n) q^(r+1)`. -/
theorem triangularPower_eq_product (q : ℂ) (n : ℕ) :
    q ^ RNotesQseries.triangular n =
      ∏ r ∈ Finset.range n, q ^ (r + 1) := by
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  symm
  calc
    (∑ r ∈ Finset.range n, (r + 1)) =
        (∑ r ∈ Finset.range n, r) +
          ∑ _r ∈ Finset.range n, 1 := by
      rw [← Finset.sum_add_distrib]
    _ = Entry_1_6_1.backwardTriangular n + n := by
      simp [Entry_1_6_1.backwardTriangular, Finset.sum_range_id]
    _ = RNotesQseries.triangular n :=
      Entry_1_6_1.backwardTriangular_add n

/-- For nonzero `q`, the outside triangular power clears every centered
factor denominator and yields the homogeneous product.  This proves the
exact algebraic equivalence between the printed numerator and the
specialization of Entry 1.7.16. -/
theorem printedProduct_mul_triangularPower
    (a b q : ℂ) (n : ℕ) (hq : q ≠ 0) :
    printedProduct a b q n * q ^ RNotesQseries.triangular n =
      homogeneousProduct a b q n := by
  rw [printedProduct, triangularPower_eq_product,
    homogeneousProduct, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r hr
  have hpower : q ^ (r + 1) ≠ 0 := pow_ne_zero _ hq
  field_simp [hpower]

/-- On the literal nonzero-base locus, every printed right summand equals its
homogeneous continuation.  The proof uses only the finite factor-clearing
identity, not convergence. -/
theorem printedRightTerm_eq_rightTerm
    (a b q : ℂ) (n : ℕ) (hq : q ≠ 0) :
    printedRightTerm a b q n = rightTerm a b q n := by
  rw [printedRightTerm, rightTerm,
    printedProduct_mul_triangularPower a b q n hq]

/-- The literal printed series and the homogeneous series agree for nonzero
`q`, by termwise equality of their finite numerators. -/
theorem printedRightSeries_eq_rightSeries
    (a b q : ℂ) (hq : q ≠ 0) :
    printedRightSeries a b q = rightSeries a b q := by
  rw [printedRightSeries, rightSeries]
  exact tsum_congr fun n => printedRightTerm_eq_rightTerm a b q n hq

/-! ## Source theorem and fidelity certificate -/

/-- Entry 1.7.17 on the full chapter disk, with the centered numerator
understood through its homogeneous continuation.  The proof is precisely the
book's substitution `x=y=q` in the corrected analytic Entry 1.7.16 theorem;
no new summation transformation is introduced. -/
theorem identity (a b q : ℂ) (hq : chapterDomain q) : statement a b q := by
  have hspecialized := Entry_1_7_16.correctedIdentity a b q q ⟨hq, hq⟩
  rw [statement, phi_eq_entry_1_7_16, phi_eq_entry_1_7_16,
    rightSeries_eq_entry_1_7_16]
  exact hspecialized

/-- Source-fidelity certificate for the one-line proof of Entry 1.7.17.  On
`q≠0`, the first conjunct proves the displayed centered-factor formula; the
second records that the same equality is exactly Entry 1.7.16 specialized at
`x=y=q`.  At `q=0`, `identity` supplies the removable homogeneous value
without pretending that the individual negative powers are literal. -/
theorem relationToSource (a b q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    printedStatement a b q ∧ Entry_1_7_16.statement a b q q := by
  have hidentity := identity a b q hq
  constructor
  · rw [printedStatement, printedRightSeries_eq_rightSeries a b q hq0]
    exact hidentity
  · simpa [Entry_1_7_16.statement, statement,
      phi_eq_entry_1_7_16, rightSeries_eq_entry_1_7_16] using hidentity

end RNotes.PartII.Chapter01.Entry_1_7_17


