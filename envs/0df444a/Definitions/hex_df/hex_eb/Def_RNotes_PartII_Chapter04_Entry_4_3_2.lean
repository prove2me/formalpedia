-- Prove2me | Definitions.hex_df.hex_eb.Def_RNotes_PartII_Chapter04_Entry_4_3_2
-- name    : RNotes_PartII_Chapter04_Entry_4_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:15:45.701197+00:00
-- url     : https://prove2.me/theorems/dfebb157-af29-5a4e-9e03-fb6f4fc7fa8c
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_2
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_2 of the rnote repository at ff7e780a.

import Definitions.hex_e3.hex_a8.Def_RNotes_PartII_Chapter04_Entry_4_3_2_Specialization

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.2

Entry 4.3.2, notebook page 41 and printed page 90, states

`sum n>=0 a^n q^(n(n+1)/2) / (-a*q^2;q^2)_n
 = sum n>=0 (q;q^2)_n (1+a*q^(4*n+1)) a^(3*n) q^(5*n^2+n)
     / (-a*q^2;q^2)_n`.

The source proof says to replace `a` by `-a` in Entry 4.3.1 and then set
`b = a`.

The displayed finite denominator can vanish on the chapter disk.  We therefore
separate the source's printed domain from the ordinary-quotient regular locus.
The denominator-cleared continuation itself is valid for every complex `a`
when `‖q‖ < 1`; this is inherited from the already-proved source-neutral
`(-a,a)` specialization of Entry 4.3.1.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_2

open RNotes
open RNotes.PartII.Chapter04.Entry_4_3_2_Specialization
open scoped BigOperators

noncomputable section

/-- The Chapter-4 disk is the only condition imposed by the printed source
statement. -/
def printedDomain (_a q : ℂ) : Prop :=
  RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain q

/-- Every finite denominator displayed in Entry 4.3.2 has ordinary field
meaning. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0

/-- Minimal regular locus for the printed quotient identity.  There are no
additional proof-only exclusions here. -/
def correctedDomain (a q : ℂ) : Prop :=
  printedDomain a q ∧ DenominatorAdmissible a q

/-- Ramanujan's right-side exponent in Entry 4.3.2. -/
def rightExponent (n : ℕ) : ℕ :=
  5 * n ^ 2 + n

@[simp] theorem rightExponent_eq_entry431_sourceExponent (n : ℕ) :
    rightExponent n =
      RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n := by
  rfl

/-! ## Literal source display -/

/-- Left summand exactly as printed. -/
noncomputable def literalLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ RNotesQseries.triangular n /
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n

/-- Left series exactly as printed. -/
noncomputable def literalLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a q n

/-- Right summand exactly as printed. -/
noncomputable def literalRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n *
      (1 + a * q ^ (4 * n + 1)) *
      a ^ (3 * n) * q ^ rightExponent n /
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n

/-- Right series exactly as printed. -/
noncomputable def literalRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a q n

/-- Entry 4.3.2 under ordinary quotient semantics.  The theorem asserting
this statement is intentionally restricted to `correctedDomain`; the raw Lean
division operation is not used to hide a displayed denominator zero. -/
def literalStatement (a q : ℂ) : Prop :=
  literalLeftSeries a q = literalRightSeries a q

/-! ## Denominator-cleared continuation -/

/-- Common analytic product which clears the displayed finite denominator. -/
noncomputable def clearingProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q ^ 2) (q ^ 2)

/-- Tail left after the first `n` displayed denominator factors are cleared. -/
noncomputable def continuationTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2)

/-- Denominator-free continuation of one left summand. -/
noncomputable def continuedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ RNotesQseries.triangular n *
    continuationTail a q n

noncomputable def continuedLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedLeftTerm a q n

/-- Denominator-free continuation of one right summand. -/
noncomputable def continuedRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n *
    (1 + a * q ^ (4 * n + 1)) *
    a ^ (3 * n) * q ^ rightExponent n *
    continuationTail a q n

noncomputable def continuedRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedRightTerm a q n

/-- Denominator-cleared continuation of the printed identity.  Unlike
`literalStatement`, this contains no parameter-dependent finite quotient. -/
def correctedStatement (a q : ℂ) : Prop :=
  continuedLeftSeries a q = continuedRightSeries a q

/-! ## The source's printed domain contains denominator zeros -/

/-- At the concrete excluded point, the first affected rational summand on
each side has nonzero numerator.  This certifies a pole of each displayed
`n=1` summand, not a nonremovable pole of either completed infinite sum. -/
theorem nonzeroNumeratorsAtDenominatorZero :
    printedDomain (-4) (1 / 2 : ℂ) ∧
      Upstream.finiteQPoch (-(-4 : ℂ) * (1 / 2 : ℂ) ^ 2)
          ((1 / 2 : ℂ) ^ 2) 1 = 0 ∧
      (-4 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ RNotesQseries.triangular 1 ≠ 0 ∧
      Upstream.finiteQPoch (1 / 2 : ℂ) ((1 / 2 : ℂ) ^ 2) 1 *
          (1 + (-4 : ℂ) * (1 / 2 : ℂ) ^ (4 * 1 + 1)) *
          (-4 : ℂ) ^ (3 * 1) *
          (1 / 2 : ℂ) ^ rightExponent 1 ≠ 0 := by
  norm_num [printedDomain,
    RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain,
    Complex.norm_real, Upstream.finiteQPoch,
    RNotesQseries.triangular, rightExponent]

/-- At `a=-4`, `q=1/2`, the `n=1` denominator is
`(1;1/4)_1 = 0`.  Thus the printed chapter disk does not by itself make the
literal quotient display meaningful. -/
theorem printedDomain_not_denominatorAdmissible :
    ∃ a q : ℂ,
      printedDomain a q ∧ ¬ DenominatorAdmissible a q := by
  refine ⟨-4, (1 / 2 : ℂ), nonzeroNumeratorsAtDenominatorZero.1, ?_⟩
  · intro hden
    have hbad := hden 1
    norm_num [Upstream.finiteQPoch] at hbad

/-! ## Identification with the compiled specialization core -/

/-- The regular locus is definitionally the one already used by the
source-neutral specialization leaf. -/
theorem correctedDomain_iff_negSelfCorrectedDomain (a q : ℂ) :
    correctedDomain a q ↔ negSelfCorrectedDomain a q := by
  rfl

/-- The source-facing continued left term is the compiled specialization
left core term. -/
theorem continuedLeftTerm_eq_negSelfLeftCoreTerm
    (a q : ℂ) (n : ℕ) :
    continuedLeftTerm a q n = negSelfLeftCoreTerm a q n := by
  rfl

/-- The source-facing continued right term is the same polynomial/tail term
proved in the specialization leaf; only commutative factor order differs. -/
theorem continuedRightTerm_eq_negSelfRightTerm
    (a q : ℂ) (n : ℕ) :
    continuedRightTerm a q n = negSelfRightTerm a q n := by
  unfold continuedRightTerm rightExponent continuationTail
  unfold negSelfRightTerm negSelfEvenTail
  unfold RNotes.PartII.Chapter04.Entry_4_3_1.evenAQTail
    RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent
  ring

/-- Series-level identification of the continued left side with the compiled
specialization core. -/
theorem continuedLeftSeries_eq_negSelfLeftCoreSeries
    (a q : ℂ) :
    continuedLeftSeries a q = negSelfLeftCoreSeries a q := by
  unfold continuedLeftSeries negSelfLeftCoreSeries
  exact tsum_congr (continuedLeftTerm_eq_negSelfLeftCoreTerm a q)

/-- Series-level identification of the continued right side with the compiled
specialization core. -/
theorem continuedRightSeries_eq_negSelfRightSeries
    (a q : ℂ) :
    continuedRightSeries a q = negSelfRightSeries a q := by
  unfold continuedRightSeries negSelfRightSeries
  exact tsum_congr (continuedRightTerm_eq_negSelfRightTerm a q)

/-- The denominator-cleared continuation holds for every complex `a` on the
whole printed Chapter-4 disk.  This includes `q=0`; the imported specialization
core handles that endpoint directly before its dense nonzero-base argument. -/
theorem correctedIdentity
    (a q : ℂ) (hprint : printedDomain a q) :
    correctedStatement a q := by
  have hq : RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain q := by
    simpa [printedDomain] using hprint
  have hcore := negSelfCoreIdentity a q hq
  unfold correctedStatement
  calc
    continuedLeftSeries a q = negSelfLeftCoreSeries a q :=
      continuedLeftSeries_eq_negSelfLeftCoreSeries a q
    _ = negSelfRightSeries a q := hcore
    _ = continuedRightSeries a q :=
      (continuedRightSeries_eq_negSelfRightSeries a q).symm

/-- Explicit zero-base endpoint for the source-facing continuation. -/
@[simp] theorem correctedStatement_q_zero (a : ℂ) :
    correctedStatement a 0 := by
  exact correctedIdentity a 0 (by
    norm_num [printedDomain,
      RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain])

/-! ## Exact finite-prefix cancellation -/

/-- Multiplying a quotient by the global clearing product replaces exactly
the first `n` finite factors by the shifted analytic tail.  The denominator
nonvanishing hypothesis is explicit; no totalized cancellation is used at a
denominator zero. -/
private theorem clearingProduct_mul_div_eq_continuationTail
    (a q c : ℂ) (hprint : printedDomain a q) (n : ℕ)
    (hden :
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0) :
    clearingProduct a q *
        (c / Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n) =
      c * continuationTail a q n := by
  have hqnorm : ‖q‖ < 1 := by
    simpa [printedDomain,
      RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain] using hprint
  have hq2 : ‖q ^ 2‖ < 1 :=
    RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q hqnorm
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (-a * q ^ 2) (q ^ 2) hq2 n
  have hshift :
      (-a * q ^ 2) * (q ^ 2) ^ n =
        -a * q ^ (2 * n + 2) := by
    calc
      (-a * q ^ 2) * (q ^ 2) ^ n =
          (-a * q ^ 2) * q ^ (2 * n) := by
        rw [(pow_mul q 2 n).symm]
      _ = -a * q ^ (2 + 2 * n) := by
        rw [pow_add]
        ring
      _ = -a * q ^ (2 * n + 2) := by
        rw [show 2 + 2 * n = 2 * n + 2 by omega]
  rw [hshift] at hsplit
  unfold clearingProduct continuationTail
  rw [hsplit]
  simp only [div_eq_mul_inv]
  calc
    (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2)) *
        (c *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹) =
      c * qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2) *
        (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹) := by
      ring
    _ = c * qPochhammerInfinity
        (-a * q ^ (2 * n + 2)) (q ^ 2) := by
      rw [mul_inv_cancel₀ hden]
      ring

/-- The common product clears every finite denominator in the printed left
series. -/
theorem clearingProduct_mul_literalLeftSeries
    (a q : ℂ) (hdom : correctedDomain a q) :
    clearingProduct a q * literalLeftSeries a q =
      continuedLeftSeries a q := by
  rw [literalLeftSeries, continuedLeftSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold literalLeftTerm continuedLeftTerm
  exact clearingProduct_mul_div_eq_continuationTail
    a q
    (a ^ n * q ^ RNotesQseries.triangular n)
    hdom.1 n (hdom.2 n)

/-- The same common product clears every finite denominator in the printed
right series. -/
theorem clearingProduct_mul_literalRightSeries
    (a q : ℂ) (hdom : correctedDomain a q) :
    clearingProduct a q * literalRightSeries a q =
      continuedRightSeries a q := by
  rw [literalRightSeries, continuedRightSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold literalRightTerm continuedRightTerm
  exact clearingProduct_mul_div_eq_continuationTail
    a q
    (Upstream.finiteQPoch q (q ^ 2) n *
      (1 + a * q ^ (4 * n + 1)) *
      a ^ (3 * n) * q ^ rightExponent n)
    hdom.1 n (hdom.2 n)

/-- On the ordinary-quotient regular locus, the clearing product is nonzero. -/
theorem clearingProduct_ne_zero
    (a q : ℂ) (hdom : correctedDomain a q) :
    clearingProduct a q ≠ 0 := by
  have hqnorm : ‖q‖ < 1 := by
    simpa [printedDomain,
      RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain] using hdom.1
  unfold clearingProduct
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-a * q ^ 2) (q ^ 2)
    (RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q hqnorm)
    hdom.2

/-! ## Relation to the verified printed formula -/

/-- On exactly the genuine finite-denominator regular locus, the
product-cleared continuation is equivalent to the literal quotient identity.
The reverse implication cancels the analytic product only after proving it
nonzero from `DenominatorAdmissible`. -/
theorem relationToSource
    (a q : ℂ) (hdom : correctedDomain a q) :
    correctedStatement a q ↔ literalStatement a q := by
  have hleft := clearingProduct_mul_literalLeftSeries a q hdom
  have hright := clearingProduct_mul_literalRightSeries a q hdom
  have hproduct := clearingProduct_ne_zero a q hdom
  constructor
  · intro hcorrected
    unfold correctedStatement at hcorrected
    unfold literalStatement
    apply mul_left_cancel₀ hproduct
    calc
      clearingProduct a q * literalLeftSeries a q =
          continuedLeftSeries a q := hleft
      _ = continuedRightSeries a q := hcorrected
      _ = clearingProduct a q * literalRightSeries a q :=
        hright.symm
  · intro hliteral
    unfold literalStatement at hliteral
    unfold correctedStatement
    calc
      continuedLeftSeries a q =
          clearingProduct a q * literalLeftSeries a q := hleft.symm
      _ = clearingProduct a q * literalRightSeries a q := by
        rw [hliteral]
      _ = continuedRightSeries a q := hright

/-- The verified Entry-4.3.2 quotient display on its exact ordinary-field
regular locus.  No literal quotient theorem is asserted on the broader
printed disk at denominator-zero points. -/
theorem literalIdentity
    (a q : ℂ) (hdom : correctedDomain a q) :
    literalStatement a q :=
  (relationToSource a q hdom).mp
    (correctedIdentity a q hdom.1)

end

end RNotes.PartII.Chapter04.Entry_4_3_2


