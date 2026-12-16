-- Prove2me | Definitions.hex_4f.hex_b9.Def_RNotes_PartII_Chapter06_Entry_6_4_5
-- name    : RNotes_PartII_Chapter06_Entry_6_4_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:25:26.448591+00:00
-- url     : https://prove2.me/theorems/4fb9f06a-e7c5-55e6-8673-8af51c2e46fd
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_4_5
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_4_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_4_5 of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Definitions.hex_58.hex_6b.Def_RNotes_PartII_Chapter06_Entry_6_4_3
import Definitions.hex_fc.hex_82.Def_RNotes_PartII_Chapter06_Entry_6_4_4

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.4.5

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.4.5,
notebook page 39, printed page 132, and one-based full-volume PDF page 140.
The source kind is a printed partial-theta identity.  Its source identifier
is `AB-LN-P2-C06-ENTRY-06.04.05-P01`; the display sums over `n = 0,1,2,...`
and says that `a` is any complex number.  The chapter's standing analytic
condition `‖q‖ < 1` is recorded by `printedDomain`; no additional restriction
on `a` is printed.  The statement transcription is `SOURCE-UNDERSPECIFIED`
for ordinary quotient semantics: the display omits nonvanishing of both
finite denominator families.  The regular-locus identity below is proved on
the exact denominator-regular locus by adding the proved identities of
Entries 6.4.3 and 6.4.4. A second, product-tail formulation clears both
denominator families and is proved for every complex `a` on the disk;
the explicit source relation cancels those products only on the ordinary locus.
-/

namespace RNotes.PartII.Chapter06.Entry_6_4_5

open RNotes
open scoped BigOperators

noncomputable section

/-- The stable source identifier for the candidate at notebook p. 39, printed
page 132 (one-based full-volume PDF page 140).  The source kind is a printed
partial-theta identity; its status is `SOURCE-UNDERSPECIFIED` because the
display omits finite denominator regularity. -/
def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.04.05-P01"

/-- The standing chapter condition `‖q‖ < 1`; the source declares `a` to be
an arbitrary complex number and adds no local restriction on it. -/
def printedDomain (_a q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Ordinary quotient regularity for both finite denominator families in the
two left-hand series.  The source's arbitrary-`a` wording does not include
these nonvanishing conditions. -/
def LiteralAdmissible (a q : ℂ) : Prop :=
  (∀ n : ℕ,
    Upstream.finiteQPoch (-a * q) (q ^ 3) (n + 1) ≠ 0) ∧
  (∀ n : ℕ,
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1) ≠ 0)

/-- The first displayed series in Entry 6.4.5, source ID
`AB-LN-P2-C06-ENTRY-06.04.05-P01`, notebook p. 39, printed p. 132, PDF
p. 140, with the source's length-`n+1` denominator and base `q^3`. -/
noncomputable def firstTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (3 * n + 1) / 2) /
    Upstream.finiteQPoch (-a * q) (q ^ 3) (n + 1)

/-- The second displayed series in Entry 6.4.5, source ID
`AB-LN-P2-C06-ENTRY-06.04.05-P01`, notebook p. 39, printed p. 132, PDF
p. 140.  Its exponent is retained as `(n+1)(3n+2)/2`, rather than being
silently related to the first series. -/
noncomputable def secondTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n + 1) *
      q ^ ((n + 1) * (3 * n + 2) / 2) /
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1)

/-- The first source series in the left side of Entry 6.4.5. -/
noncomputable def firstSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstTerm a q n

/-- The second source series in the left side of Entry 6.4.5. -/
noncomputable def secondSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondTerm a q n

/-- The right-hand summand of Entry 6.4.5, source ID
`AB-LN-P2-C06-ENTRY-06.04.05-P01`, notebook p. 39, printed p. 132, PDF
p. 140. -/
noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (3 * n) * q ^ (3 * n * (3 * n + 1) / 2) *
    (1 - a ^ 2 * q ^ (6 * n + 3))

/-- The literal printed identity in Entry 6.4.5, source ID
`AB-LN-P2-C06-ENTRY-06.04.05-P01`, on notebook p. 39 and printed p. 132 (PDF
p. 140).  The two left series are kept as separate declarations so the
source's two summation lanes are not inferred from one another. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  firstSeries a q + secondSeries a q = ∑' n : ℕ, rightTerm a q n

/-- The printed condition `‖q‖ < 1` does not imply ordinary quotient
regularity for either displayed denominator family.  The first witness uses
`a = -2`, making `(-a*q;q^3)_(1) = 0`; the second uses `a = -4`, making
`(-a*q^2;q^3)_(1) = 0`, both at `q = 1/2`.  This records the source omission
without declaring the complete printed identity false. -/
theorem printedDomain_has_literal_failures :
    (printedDomain (-2) (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible (-2) (1 / 2 : ℂ)) ∧
      (printedDomain (-4) (1 / 2 : ℂ) ∧
        ¬ LiteralAdmissible (-4) (1 / 2 : ℂ)) := by
  constructor
  · constructor
    · norm_num [printedDomain, Complex.norm_real]
    · intro hreg
      have hbad := hreg.1 0
      norm_num [LiteralAdmissible, Upstream.finiteQPoch,
        RNotesQseries.qPoch] at hbad
  · constructor
    · norm_num [printedDomain, Complex.norm_real]
    · intro hreg
      have hbad := hreg.2 0
      norm_num [LiteralAdmissible, Upstream.finiteQPoch,
        RNotesQseries.qPoch] at hbad

/-! ## The regular-locus identity (sum of Entries 6.4.3 and 6.4.4)

The book proves Entry 6.4.5 by adding Entries 6.4.3 and 6.4.4.  On the
exact denominator-regular locus the two `(1/2)(psi a q - 3 a q psi(a^3,q^9))`
correction terms cancel, and the two `(1/2) rightMain` rows combine to the
displayed right-hand series.
-/

/-- The first left series is exactly the normalized left row of Entry 6.4.3. -/
theorem firstSeries_eq_literalLeftSeries (a q : ℂ) :
    firstSeries a q = Entry_6_4_3.literalLeftSeries a q := by
  apply tsum_congr
  intro n
  rfl

/-- The second left series is exactly the corrected left row of Entry 6.4.4,
whose exponent `correctedExponent n` is the printed `(n+1)(3n+2)/2`. -/
theorem secondSeries_eq_correctedLeftSeries (a q : ℂ) :
    secondSeries a q = Entry_6_4_4.correctedLeftSeries a q := by
  apply tsum_congr
  intro n
  unfold secondTerm Entry_6_4_4.correctedLeftTerm
  rw [Entry_6_4_4.correctedExponent_eq_sourceRoute]

/-- The displayed right-hand series is exactly the main row of Entry 6.4.3. -/
theorem rightSeries_eq_rightMainSeries (a q : ℂ) :
    (∑' n : ℕ, rightTerm a q n) = Entry_6_4_3.rightMainSeries a q := by
  apply tsum_congr
  intro n
  rfl

/-- The two entries transcribe the same main right row, so their series agree
termwise. -/
theorem rightMainSeries_644_eq_643 (a q : ℂ) :
    Entry_6_4_4.rightMainSeries a q =
      Entry_6_4_3.rightMainSeries a q := by
  unfold Entry_6_4_4.rightMainSeries Entry_6_4_3.rightMainSeries
  apply tsum_congr
  intro n
  rfl

/-- The two literal quotient rows are absolutely summable on the exact
ordinary locus. This makes the source sum of series meaningful independently
of Lean's totalized `tsum` value. The first estimate comes from Entry 6.4.3;
the second transports Entry 6.4.4's corrected, integer-exponent estimate. -/
theorem literalTerms_summable (a q : ℂ) (hq : printedDomain a q)
    (hreg : LiteralAdmissible a q) :
    Summable (firstTerm a q) ∧ Summable (secondTerm a q) := by
  constructor
  · exact Entry_6_4_3.literalLeftTerm_summable a q hq hreg.1
  · apply (Entry_6_4_4.correctedLeftTerm_summable a q hq hreg.2).congr
    intro n
    unfold secondTerm Entry_6_4_4.correctedLeftTerm
    rw [Entry_6_4_4.correctedExponent_eq_sourceRoute]

/-- Entry 6.4.5 on the exact denominator-regular locus: the sum of the two
left series equals the displayed right series, obtained by adding the proved
regular-locus identities of Entries 6.4.3 and 6.4.4. -/
theorem entry (a q : ℂ) (hq : printedDomain a q)
    (hreg : LiteralAdmissible a q) :
    literalStatement a q := by
  have hq' : Entry_6_4_1.chapterDomain q := by
    first | exact hq | (have hsimpa_aux := hq; simp [printedDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [printedDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta printedDomain; simpa [printedDomain] using hq) | simpa [printedDomain] using hq
  have hdom : Entry_6_4_4.printedDomain a q := by
    simpa [Entry_6_4_4.printedDomain] using hq'
  have hr : (Complex.sqrt q) ^ 2 = q := by
    unfold Complex.sqrt
    rw [← Complex.cpow_nat_mul]
    norm_num
  have h3 := Entry_6_4_3.entry a q hq' hreg.1
  have h4 := Entry_6_4_4.regularLocusIdentity a q (Complex.sqrt q) hdom hr hreg.2
  rw [literalStatement, firstSeries_eq_literalLeftSeries,
    secondSeries_eq_correctedLeftSeries, rightSeries_eq_rightMainSeries]
  let P : ℂ :=
    Entry_6_4_1.psi a q - 3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9)
  calc
    Entry_6_4_3.literalLeftSeries a q + Entry_6_4_4.correctedLeftSeries a q
        = (1 / 2 : ℂ) * Entry_6_4_3.rightMainSeries a q +
            (1 / 2 : ℂ) * P +
          ((1 / 2 : ℂ) * Entry_6_4_3.rightMainSeries a q -
            (1 / 2 : ℂ) * P) := by
              rw [h3, h4, rightMainSeries_644_eq_643]
    _ = Entry_6_4_3.rightMainSeries a q := by
      ring

/-! ## A product-tail identity without quotient poles

Let `D1=(-a*q;q^3)_∞` and `D2=(-a*q^2;q^3)_∞`. Replace each finite
quotient by its complementary infinite tail and multiply it by the other
row's full product. The continued left side is therefore
`D2*continuedLeft643 + D1*continuedLeft644`. Adding the two independently
proved continued identities cancels the partial-theta correction and proves
the source identity multiplied by `D1*D2`, for every `a` on the open disk.
No factor is cancelled until the ordinary source relation is recovered.
-/

/-- The product of the two full denominator families. Each family clears
its own finite quotients; their product clears both rows simultaneously. -/
noncomputable def clearingProduct (a q : ℂ) : ℂ :=
  Entry_6_4_3.clearingProduct a q * Entry_6_4_4.clearingProduct a q

/-- The actual continued left side: each row contains complementary infinite
product tails, multiplied by the other denominator family's full product.
This definition contains no finite quotient and remains meaningful at poles
of either printed series. -/
noncomputable def continuedLeftSeries (a q : ℂ) : ℂ :=
  Entry_6_4_4.clearingProduct a q * Entry_6_4_3.continuedLeftSeries a q +
    Entry_6_4_3.clearingProduct a q * Entry_6_4_4.continuedLeftSeries a q

/-- The pole-safe form of Entry 6.4.5, using the actual complementary tails
and the unchanged printed right-hand series. The only domain restriction
needed for its proof is `‖q‖<1`; both parameter-denominator products may vanish. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  continuedLeftSeries a q = clearingProduct a q * ∑' n : ℕ, rightTerm a q n

/-- Both continued rows are convergent series for every parameter on the
disk. The two estimates are inherited from the genuine complementary-tail
constructions of Entries 6.4.3 and 6.4.4, not from ordinary-quotient values. -/
theorem continuedTerms_summable (a q : ℂ) (hq : printedDomain a q) :
    Summable (Entry_6_4_3.continuedLeftTerm a q) ∧
      Summable (Entry_6_4_4.continuedLeftTerm a q) := by
  exact ⟨Entry_6_4_3.continuedLeftTerm_summable a q hq,
    Entry_6_4_4.continuedLeftTerm_summable a q hq⟩

/-- On the literal regular locus, multiplying the sum of the two source
series by the full clearing product gives exactly the continued left side.
The two finite-prefix/tail bridges clear one row each; distributivity supplies
the other denominator factor, without assuming the corrected identity. -/
theorem clearingProduct_mul_source (a q : ℂ) (hq : printedDomain a q)
    (hreg : LiteralAdmissible a q) :
    clearingProduct a q * (firstSeries a q + secondSeries a q) =
      continuedLeftSeries a q := by
  have hfirst := Entry_6_4_3.relationToSource a q hq hreg.1
  have hsecond := Entry_6_4_4.relationToSource a q 0 hq hreg.2
  rw [← firstSeries_eq_literalLeftSeries] at hfirst
  rw [← secondSeries_eq_correctedLeftSeries] at hsecond
  rw [continuedLeftSeries, ← hfirst, ← hsecond, clearingProduct]
  ring

/-- Ordinary finite-denominator regularity makes both infinite clearing
products nonzero. This follows from convergence on the disk and nonvanishing
of every finite prefix; it is the precise hypothesis needed for cancellation. -/
theorem clearingProduct_ne_zero (a q : ℂ) (hq : printedDomain a q)
    (hreg : LiteralAdmissible a q) : clearingProduct a q ≠ 0 := by
  have hQ : ‖q^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hfirst : ∀ n : ℕ, Upstream.finiteQPoch (-a*q) (q^3) n ≠ 0 := by
    intro n
    cases n with
    | zero => simp
    | succ n => exact hreg.1 n
  have hsecond : ∀ n : ℕ, Upstream.finiteQPoch (-a*q^2) (q^3) n ≠ 0 := by
    intro n
    cases n with
    | zero => simp
    | succ n => exact hreg.2 n
  unfold clearingProduct Entry_6_4_3.clearingProduct Entry_6_4_4.clearingProduct
  exact mul_ne_zero
    (qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hfirst)
    (qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hsecond)

/-- The source and product-tail statements are equivalent on the exact
ordinary quotient locus. Unlike the unrestricted corrected theorem, this
bridge cancels the two full denominator products, whose nonvanishing is
proved from the literal finite-prefix conditions. -/
theorem relationToSource (a q : ℂ) (hq : printedDomain a q)
    (hreg : LiteralAdmissible a q) :
    correctedStatement a q ↔ literalStatement a q := by
  rw [correctedStatement, ← clearingProduct_mul_source a q hq hreg,
    literalStatement]
  constructor
  · intro h
    exact mul_left_cancel₀ (clearingProduct_ne_zero a q hq hreg) h
  · intro h
    rw [h]

/-- Entry 6.4.5 after clearing both denominator families, valid for every
complex `a` on the open disk, including zeros of either family. Multiply
Entry 6.4.3's continued identity by the second clearing product and
Entry 6.4.4's by the first; the opposite partial-theta corrections cancel.
The argument follows the source's addition step while using its corrected
Entry 6.4.4 predecessor and genuine product tails at quotient poles. -/
theorem correctedIdentity (a q : ℂ) (hq : printedDomain a q) :
    correctedStatement a q := by
  have hr : (Complex.sqrt q)^2 = q := by
    unfold Complex.sqrt
    rw [← Complex.cpow_nat_mul]
    norm_num
  have hfirst := Entry_6_4_3.correctedIdentity a q hq
  have hsecond := Entry_6_4_4.correctedIdentity a q (Complex.sqrt q) hq hr
  rw [Entry_6_4_4.correctedStatement] at hsecond
  rw [correctedStatement, continuedLeftSeries, clearingProduct,
    hfirst, hsecond, Entry_6_4_3.correctedRightSeries,
    Entry_6_4_4.correctedRightSeries_eq_sourceRHS a q hq,
    rightMainSeries_644_eq_643, rightSeries_eq_rightMainSeries]
  ring

end

end RNotes.PartII.Chapter06.Entry_6_4_5


