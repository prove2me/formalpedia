-- Prove2me | Definitions.hex_fc.hex_82.Def_RNotes_PartII_Chapter06_Entry_6_4_4
-- name    : RNotes_PartII_Chapter06_Entry_6_4_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:19:46.044225+00:00
-- url     : https://prove2.me/theorems/fc82da8f-998f-5977-b19e-0cf6f7bd381b
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_4_4
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_4_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 64 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_4_4 of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_29.hex_13.Def_RNotes_PartII_Chapter06_Entry_6_4_1
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Definitions.hex_58.hex_6b.Def_RNotes_PartII_Chapter06_Entry_6_4_3
import Definitions.hex_63.hex_26.Def_RNotes_PartII_Chapter06_Entry_6_4_2
import Definitions.hex_28.hex_92.Def_RNotes_PartII_Chapter06_Entry_6_3_4_Auxiliary

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.4.4

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.4.4
(notebook page 38), is printed on page 131 and occupies one-based
full-volume PDF page 139 in the sealed source used for this pass.

Source metadata:

* source ID: `AB-LN-P2-C06-ENTRY-06.04.04-P01`;
* source kind: q-hypergeometric identity with a finite q-Pochhammer
  denominator and a half-integral exponent;
* literal variables and ranges: `a, q` are complex and every displayed index
  is `n >= 0`; the denominator is `(-a*q^2; q^3)_(n+1)` and the printed left
  exponent is `(n+1)(3n+1)/2`, which is half-integral when `n` is even;
* literal condition: the Chapter 6 convention is `|q| < 1`;
* ambiguity/correction/omission status: two defects are recorded, neither
  repaired by altering the literal display.

Defect 1 (statement/proof mismatch). The printed proof replaces `a` by `a*q`
in the entry above and multiplies both sides by `a*q`; direct exponent
arithmetic then gives the left exponent `(n+1)(3n+2)/2` on that transformed
side, not the displayed `(n+1)(3n+1)/2`. The proof line itself equates the
transformed left side to the residue-1-minus-residue-2 difference of `psi`,
which is the same target as the displayed right side. The corrected left
summand (exponent `(n+1)(3n+2)/2`) is therefore exposed as
`correctedLeftTerm` alongside the literal one.

Defect 2 (formalization mismatch). Interpreting the displayed exponent using
natural-number division would round down its half-integral values; at `n=0`
it would replace `q^(1/2)` by `1`. We retain an explicit square root `r`
satisfying `r^2=q` and use `r^((n+1)(3n+1))`. The book does not specify a
complex square-root branch, so the literal statement records the choice.

The source's omitted denominator regularity is recorded separately as
`LiteralAdmissible`; the failure certificate below exhibits the omitted
premise without refuting the identity at its regular points.
-/

namespace RNotes.PartII.Chapter06.Entry_6_4_4

open RNotes
open scoped BigOperators

noncomputable section

def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.04.04-P01"

/-- The Chapter 6 disk condition used by the source context. -/
def printedDomain (_a q : ℂ) : Prop :=
  Entry_6_4_1.chapterDomain q

/-- Ordinary quotient regularity for the finite denominator in the display. -/
def LiteralAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1) ≠ 0

/-- The printed summand with an explicit choice `r^2=q` for the half-powers.
The natural power of `r` preserves the half-integral exponent exactly,
including the factor `r` at `n=0`; it never rounds the exponent down. -/
noncomputable def literalLeftTerm (a q r : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n + 1) *
      r ^ ((n + 1) * (3 * n + 1)) /
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1)

/-- The source's left series for the selected square-root branch. Its
ordinary quotient interpretation also requires `LiteralAdmissible a q`. -/
noncomputable def literalLeftSeries (a q r : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a q r n

/-- The first printed summand retains the square root of `q`. This exact
evaluation distinguishes the half-power transcription from the erroneous
natural-division interpretation, whose first numerator would be `a`. -/
theorem literalLeftTerm_zero (a q r : ℂ) :
    literalLeftTerm a q r 0 = a * r / (1 + a * q ^ 2) := by
  simp [literalLeftTerm]

/-- The integral-exponent series on the right side of Entry 6.4.4. -/
noncomputable def rightMainTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (3 * n) * q ^ (3 * n * (3 * n + 1) / 2) *
    (1 - a ^ 2 * q ^ (6 * n + 3))

noncomputable def rightMainSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightMainTerm a q n

/-- The printed identity with its square-root choice made explicit. Source
semantics additionally uses `printedDomain a q` and `LiteralAdmissible a q`.
This proposition records the defective display, not a theorem asserting it;
the proved corrected identities below use a different left exponent. -/
noncomputable def literalStatement (a q r : ℂ) : Prop :=
  r ^ 2 = q ∧
    literalLeftSeries a q r =
      (1 / 2 : ℂ) * rightMainSeries a q -
        (1 / 2 : ℂ) *
          (Entry_6_4_1.psi a q -
            3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9))


/-!
The source proof line (6.4.4) on the right computes the displayed right
side as `1/2 * (residue-0 row - residue-2 row) - 1/2 * (total - 3 *
residue-1 row)`, which simplifies exactly to `residue-1 row - residue-2
row`.  The theorem below records that coefficient bookkeeping for the
reindexed rows; the series regrouping is the analytic content of the
eventual regular-locus capstone and is left to the producer.
-/
theorem rightSideCoefficient_bookkeeping (a q : ℂ) (n : ℕ) :
    (1 / 2 : ℂ) * (Entry_6_4_1.psiTerm a q (3 * n) -
      Entry_6_4_1.psiTerm a q (2 + 3 * n)) -
      (1 / 2 : ℂ) *
        (Entry_6_4_1.psiTerm a q (1 + 3 * n) -
          3 * a * q * Entry_6_4_1.psiTerm (a ^ 3) (q ^ 9) n) =
      (3 * a * q * Entry_6_4_1.psiTerm (a ^ 3) (q ^ 9) n -
        Entry_6_4_1.psiTerm a q (1 + 3 * n) +
        Entry_6_4_1.psiTerm a q (3 * n) -
        Entry_6_4_1.psiTerm a q (2 + 3 * n)) / 2 := by
  ring

/-- The printed disk does not make the displayed ordinary quotient defined.
At `a = -16` and `q = 1/4`, the length-one finite product has first factor
`1 - 1 = 0`.  This records the omitted denominator premise without refuting
the displayed identity at its regular points. -/
theorem printedDomain_does_not_imply_literalAdmissible :
    printedDomain (-16) (1 / 4 : ℂ) ∧
      ¬ LiteralAdmissible (-16) (1 / 4 : ℂ) := by
  constructor
  · norm_num [printedDomain, Entry_6_4_1.chapterDomain,
      Complex.norm_real]
  · intro hreg
    have hbad := hreg 0
    norm_num [LiteralAdmissible, Upstream.finiteQPoch,
      RNotesQseries.qPoch] at hbad


/-! ## Corrected Entry 6.4.4

The source display has the branch-dependent power

  r^((n+1)(3*n+1))

which is `q^((n+1)(3*n+1)/2)` when `r^2=q`.  The proof instruction immediately
following the display instead produces

  q^((n+1)(3*n+2)/2).

Numerical sanity checks (not hypotheses):

* `(a,q,r) = (0.5, 0.2, 0.4472135954999579...)`:
  printed left `≈ 0.2190263`, corrected left `≈ 0.0980000064`,
  displayed right `≈ 0.0980000064`;
* `(a,q,r) = (1, 0.25, 0.5)`:
  printed left `≈ 0.4669158`, corrected left `≈ 0.234375953`,
  displayed right `≈ 0.234375953`.

There is also a first-order diagnostic: at `a=0`, the coefficient of
`a` in the printed left side is `r`, whereas the coefficient of `a` in the
right side is `q`; hence the printed display cannot hold for a general branch
`r^2=q`.  Accordingly, `literalStatement` above is left untouched and no
`faithfulOriginal` theorem is registered for it.

The corrected proof does not assert the book's one-line `a*q` substitution as
a theorem.  Instead it uses the already-globalized Entry 9.4.1 product-tail
identity, whose local seed is the reciprocal-parameter Rogers--Fine endpoint,
at base `q^3`; the existing cubic-axis bridge then identifies its partial-theta
side. -/

/-- A division-free form of the corrected exponent. -/
def correctedExponent (n : ℕ) : ℕ :=
  3 * RNotesQseries.triangular n + n + 1

/-- The corrected exponent is exactly `(n+1)(3n+2)/2`. -/
theorem correctedExponent_eq_sourceRoute (n : ℕ) :
    correctedExponent n = (n + 1) * (3 * n + 2) / 2 := by
  have htri := RNotesQseries.two_mul_triangular n
  have h :
      (n + 1) * (3 * n + 2) = 2 * correctedExponent n := by
    unfold correctedExponent
    nlinarith
  rw [h]
  omega

private theorem correctedExponent_pos (n : ℕ) : 0 < correctedExponent n := by
  unfold correctedExponent
  omega

/-- The corrected left summand.  It is branch-independent. -/
noncomputable def correctedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n + 1) * q ^ correctedExponent n /
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1)

noncomputable def correctedLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, correctedLeftTerm a q n

/-- The corrected right row, written as the difference of residue classes
`1 mod 3` and `2 mod 3` of `psi`. -/
noncomputable def correctedRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Entry_6_4_1.psiTerm a q (1 + 3 * n) -
    Entry_6_4_1.psiTerm a q (2 + 3 * n)

noncomputable def correctedRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, correctedRightTerm a q n

/-- The corrected ordinary-quotient identity.  Its right side is exactly the
right side already transcribed in `literalStatement`; only the left exponent
is corrected. -/
noncomputable def correctedLiteralStatement (a q : ℂ) : Prop :=
  correctedLeftSeries a q =
    (1 / 2 : ℂ) * rightMainSeries a q -
      (1 / 2 : ℂ) *
        (Entry_6_4_1.psi a q -
          3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9))

/-- The analytic product clearing all corrected finite denominators. -/
noncomputable def clearingProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q ^ 2) (q ^ 3)

/-- The complementary product tail after the first `n+1` denominator factors. -/
noncomputable def continuationTail (a q : ℂ) (n : ℕ) : ℂ :=
  Entry_6_3_1_Coefficients.shiftedTail (a * q ^ 2) (q ^ 3) n

/-- Product-cleared corrected left summand. -/
noncomputable def continuedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n + 1) * q ^ correctedExponent n *
    continuationTail a q n

noncomputable def continuedLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedLeftTerm a q n

/-- Pole-safe corrected form of Entry 6.4.4. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  continuedLeftSeries a q =
    clearingProduct a q * correctedRightSeries a q

private theorem cubedBase_norm_lt_one (q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) : ‖q ^ 3‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- The source's `n+1` admissibility convention also gives the empty prefix. -/
theorem literalAdmissible_allPrefixes (a q : ℂ)
    (hreg : LiteralAdmissible a q) :
    ∀ n : ℕ, Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) n ≠ 0 := by
  intro n
  cases n with
  | zero => simp [Upstream.finiteQPoch]
  | succ n => simpa [Nat.succ_eq_add_one] using hreg n

private theorem norm_pow_correctedExponent_le
    (q : ℂ) (hq : Entry_6_4_1.chapterDomain q) (n : ℕ) :
    ‖q‖ ^ correctedExponent n ≤
      ‖q ^ 3‖ ^ RNotesQseries.triangular n := by
  have htail : ‖q‖ ^ (n + 1) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hsplit :
      correctedExponent n =
        3 * RNotesQseries.triangular n + n + 1 := by
    unfold correctedExponent
    rfl
  rw [hsplit]
  have hsplit2 :
      (‖q‖ : ℝ) ^ (3 * RNotesQseries.triangular n + n + 1) =
        (‖q‖ ^ 3) ^ RNotesQseries.triangular n * ‖q‖ ^ (n + 1) := by
    rw [Nat.add_assoc]
    rw [pow_add, pow_mul]
  rw [hsplit2]
  calc
    (‖q‖ ^ 3) ^ RNotesQseries.triangular n *
        ‖q‖ ^ (n + 1) ≤
      (‖q‖ ^ 3) ^ RNotesQseries.triangular n * 1 := by
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ‖q ^ 3‖ ^ RNotesQseries.triangular n := by
      rw [norm_pow, mul_one]

/-- Absolute convergence of the corrected ordinary quotient on the exact
finite-denominator regular locus. -/
theorem correctedLeftTerm_summable (a q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q)
    (hreg : LiteralAdmissible a q) :
    Summable (correctedLeftTerm a q) := by
  have hQ := cubedBase_norm_lt_one q hq
  have hall := literalAdmissible_allPrefixes a q hreg
  have hinf := qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-a * q ^ 2) (q ^ 3) hQ hall
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-a * q ^ 2) (q ^ 3) hQ hinf
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) 0)⁻¹).trans (hC 0)
  have hbase :=
    RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
      (‖a‖ ^ 2) (q ^ 3) (pow_nonneg (norm_nonneg a) 2) hQ
  have hmajor : Summable (fun n : ℕ =>
      (C * ‖a‖) *
        ((‖a‖ ^ 2) ^ n *
          ‖(q ^ 3) ^ RNotesQseries.triangular n‖)) :=
    hbase.mul_left (C * ‖a‖)
  apply hmajor.of_norm_bounded
  intro n
  have hqdec := norm_pow_correctedExponent_le q hq n
  simp only [correctedLeftTerm, div_eq_mul_inv, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow]
  rw [show ‖a‖ ^ (2 * n + 1) = ‖a‖ * (‖a‖ ^ 2) ^ n by
    cases n with
    | zero => simp
    | succ n =>
        rw [pow_add, pow_one, pow_mul]
        ring_nf]
  have hbound :
      ‖a‖ * (‖a‖ ^ 2) ^ n * ‖q‖ ^ correctedExponent n *
          ‖(Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1))⁻¹‖ ≤
        C * (‖a‖ * (‖a‖ ^ 2) ^ n) *
          ‖q ^ 3‖ ^ RNotesQseries.triangular n := by
    calc
      ‖a‖ * (‖a‖ ^ 2) ^ n * ‖q‖ ^ correctedExponent n *
            ‖(Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1))⁻¹‖
          = (‖a‖ * (‖a‖ ^ 2) ^ n) *
            (‖q‖ ^ correctedExponent n *
              ‖(Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1))⁻¹‖) := by
        ring_nf
      _ ≤ (‖a‖ * (‖a‖ ^ 2) ^ n) *
            (‖q ^ 3‖ ^ RNotesQseries.triangular n * C) := by
        gcongr <;>
        (try exact hC (n + 1)) <;>
        (try exact norm_pow_correctedExponent_le q hq n) <;>
        norm_num
      _ = C * (‖a‖ * (‖a‖ ^ 2) ^ n) *
            ‖q ^ 3‖ ^ RNotesQseries.triangular n := by
        ring_nf
  simpa [mul_assoc, mul_comm, mul_left_comm] using hbound

/-- The product-cleared corrected left row is absolutely summable for every
complex `a` on `|q|<1`. -/
theorem continuedLeftTerm_summable (a q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) :
    Summable (continuedLeftTerm a q) := by
  have hQ := cubedBase_norm_lt_one q hq
  obtain ⟨C, hC0, hC⟩ :=
    Entry_6_3_1_Coefficients.exists_shiftedTail_norm_bound
      (a * q ^ 2) (q ^ 3) hQ
  have hbase :=
    RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
      (‖a‖ ^ 2) (q ^ 3) (pow_nonneg (norm_nonneg a) 2) hQ
  have hmajor : Summable (fun n : ℕ =>
      (C * ‖a‖) *
        ((‖a‖ ^ 2) ^ n *
          ‖(q ^ 3) ^ RNotesQseries.triangular n‖)) :=
    hbase.mul_left (C * ‖a‖)
  apply hmajor.of_norm_bounded
  intro n
  have hqdec := norm_pow_correctedExponent_le q hq n
  have htail : ‖continuationTail a q n‖ ≤ C := by
    simpa [continuationTail] using hC n
  simp only [continuedLeftTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  rw [show ‖a‖ ^ (2 * n + 1) = ‖a‖ * (‖a‖ ^ 2) ^ n by
    cases n with
    | zero => simp
    | succ n =>
        rw [pow_add, pow_one, pow_mul]
        ring_nf]
  have hbound :
      ‖a‖ * (‖a‖ ^ 2) ^ n * ‖q‖ ^ correctedExponent n *
          ‖continuationTail a q n‖ ≤
        C * (‖a‖ * (‖a‖ ^ 2) ^ n) *
          ‖q ^ 3‖ ^ RNotesQseries.triangular n := by
    calc
      ‖a‖ * (‖a‖ ^ 2) ^ n * ‖q‖ ^ correctedExponent n *
            ‖continuationTail a q n‖
          = (‖a‖ * (‖a‖ ^ 2) ^ n) *
            (‖q‖ ^ correctedExponent n *
              ‖continuationTail a q n‖) := by
        ring_nf
      _ ≤ (‖a‖ * (‖a‖ ^ 2) ^ n) *
            (‖q ^ 3‖ ^ RNotesQseries.triangular n * C) := by
        gcongr <;>
        (try exact hC (n + 1)) <;>
        (try exact norm_pow_correctedExponent_le q hq n) <;>
        norm_num
      _ = C * (‖a‖ * (‖a‖ ^ 2) ^ n) *
            ‖q ^ 3‖ ^ RNotesQseries.triangular n := by
        ring_nf
  simpa [mul_assoc, mul_comm, mul_left_comm] using hbound

private theorem residueOne_injective :
    Function.Injective (fun n : ℕ => 1 + 3 * n) := by
  intro m n h
  have h1 : 3 * m = 3 * n := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add] using h
  exact (Nat.mul_right_inj (show (3 : ℕ) ≠ 0 from by norm_num)).mp h1

private theorem residueTwo_injective :
    Function.Injective (fun n : ℕ => 2 + 3 * n) := by
  intro m n h
  have h1 : 3 * m = 3 * n := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add] using h
  exact (Nat.mul_right_inj (show (3 : ℕ) ≠ 0 from by norm_num)).mp h1

private theorem residueZero_injective :
    Function.Injective (fun n : ℕ => 3 * n) := by
  intro m n h
  exact (Nat.mul_right_inj (show (3 : ℕ) ≠ 0 from by norm_num)).mp h

/-- Absolute convergence of the corrected residue-difference row. -/
theorem correctedRightTerm_summable (a q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) :
    Summable (correctedRightTerm a q) := by
  have hs := Entry_6_4_1.psiTerm_summable a q hq
  have h1 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (1 + 3 * n)) :=
    hs.comp_injective residueOne_injective
  have h2 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (2 + 3 * n)) :=
    hs.comp_injective residueTwo_injective
  first | exact h1.sub h2 | (have hsimpa_aux := h1.sub h2; simp [correctedRightTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h1.sub h2; simp [correctedRightTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta correctedRightTerm; simpa [correctedRightTerm] using h1.sub h2) | simpa [correctedRightTerm] using h1.sub h2

private theorem correctedRightTerm_eq_factored (a q : ℂ) (n : ℕ) :
    correctedRightTerm a q n =
      Entry_6_4_1.psiTerm a q (1 + 3 * n) *
        (1 - a * q ^ (3 * n + 2)) := by
  unfold correctedRightTerm
  rw [show 2 + 3 * n = (1 + 3 * n) + 1 by omega,
    Entry_6_4_1.psiTerm_succ]
  rw [show (1 + 3 * n) + 1 = 3 * n + 2 by omega]
  ring

/-! ## The corrected residue row is the displayed right side -/

private theorem psi_residue_decomposition (a q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) :
    Entry_6_4_1.psi a q =
      (∑' n : ℕ, Entry_6_4_1.psiTerm a q (3 * n)) +
      (∑' n : ℕ, Entry_6_4_1.psiTerm a q (1 + 3 * n)) +
      ∑' n : ℕ, Entry_6_4_1.psiTerm a q (2 + 3 * n) := by
  have hs := Entry_6_4_1.psiTerm_summable a q hq
  rw [Entry_6_4_1.psi, Nat.sumByResidueClasses hs 3]
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by
    decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num
  have hval1 : (1 : ZMod 3).val = 1 := by decide
  have hval2 : (2 : ZMod 3).val = 2 := by decide
  rw [hval1, hval2]
  ring

private theorem rightMainTerm_eq_residue_difference (a q : ℂ) (n : ℕ) :
    rightMainTerm a q n =
      Entry_6_4_1.psiTerm a q (3 * n) -
        Entry_6_4_1.psiTerm a q (2 + 3 * n) := by
  simpa [rightMainTerm, Entry_6_4_3.rightMainTerm] using
    Entry_6_4_3.rightMainTerm_eq_psi_residue_difference a q n

private theorem rightMainSeries_eq_residue_zero_sub_two (a q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) :
    rightMainSeries a q =
      (∑' n : ℕ, Entry_6_4_1.psiTerm a q (3 * n)) -
        ∑' n : ℕ, Entry_6_4_1.psiTerm a q (2 + 3 * n) := by
  have hs := Entry_6_4_1.psiTerm_summable a q hq
  have h0 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (3 * n)) :=
    hs.comp_injective residueZero_injective
  have h2 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (2 + 3 * n)) :=
    hs.comp_injective residueTwo_injective
  have hmain : Summable (rightMainTerm a q) := by
    apply (h0.sub h2).congr
    intro n
    exact (rightMainTerm_eq_residue_difference a q n).symm
  rw [rightMainSeries]
  calc
    (∑' n : ℕ, rightMainTerm a q n) =
        ∑' n : ℕ,
          (Entry_6_4_1.psiTerm a q (3 * n) -
            Entry_6_4_1.psiTerm a q (2 + 3 * n)) :=
      tsum_congr (rightMainTerm_eq_residue_difference a q)
    _ = _ := h0.tsum_sub h2

private theorem correctedRightSeries_eq_residue_one_sub_two (a q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) :
    correctedRightSeries a q =
      (∑' n : ℕ, Entry_6_4_1.psiTerm a q (1 + 3 * n)) -
        ∑' n : ℕ, Entry_6_4_1.psiTerm a q (2 + 3 * n) := by
  have hs := Entry_6_4_1.psiTerm_summable a q hq
  have h1 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (1 + 3 * n)) :=
    hs.comp_injective residueOne_injective
  have h2 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (2 + 3 * n)) :=
    hs.comp_injective residueTwo_injective
  rw [correctedRightSeries]
  simpa [correctedRightTerm] using h1.tsum_sub h2

private theorem residueOneSeries_eq (a q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) :
    (∑' n : ℕ, Entry_6_4_1.psiTerm a q (1 + 3 * n)) =
      a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9) := by
  have hs := Entry_6_4_1.psiTerm_summable a q hq
  have h1 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (1 + 3 * n)) :=
    hs.comp_injective residueOne_injective
  have hq9 : ‖q ^ 9‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h3 := Entry_6_4_1.psiTerm_summable (a ^ 3) (q ^ 9) hq9
  calc
    (∑' n : ℕ, Entry_6_4_1.psiTerm a q (1 + 3 * n)) =
        ∑' n : ℕ, (a * q) *
          Entry_6_4_1.psiTerm (a ^ 3) (q ^ 9) n := by
      exact tsum_congr (Entry_6_4_2.psiTerm_residue_one a q)
    _ = (a * q) *
        (∑' n : ℕ, Entry_6_4_1.psiTerm (a ^ 3) (q ^ 9) n) := by
      exact h3.tsum_mul_left (a * q)
    _ = a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9) := by
      rfl

/-- The residue-difference row is algebraically exactly the right side already
printed in Entry 6.4.4. -/
theorem correctedRightSeries_eq_sourceRHS (a q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) :
    correctedRightSeries a q =
      (1 / 2 : ℂ) * rightMainSeries a q -
        (1 / 2 : ℂ) *
          (Entry_6_4_1.psi a q -
            3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9)) := by
  have hres1 := residueOneSeries_eq a q hq
  have hres0 : rightMainSeries a q =
      (∑' n : ℕ, Entry_6_4_1.psiTerm a q (3 * n)) -
        ∑' n : ℕ, Entry_6_4_1.psiTerm a q (2 + 3 * n) :=
    rightMainSeries_eq_residue_zero_sub_two a q hq
  have hpsi := psi_residue_decomposition a q hq
  rw [correctedRightSeries_eq_residue_one_sub_two a q hq,
    hres0, hpsi]
  rw [hres1]
  ring_nf

/-! ## Clearing the corrected finite quotient -/

private theorem clearingProduct_mul_correctedLeftTerm
    (a q : ℂ) (hq : Entry_6_4_1.chapterDomain q)
    (hreg : LiteralAdmissible a q) (n : ℕ) :
    clearingProduct a q * correctedLeftTerm a q n =
      continuedLeftTerm a q n := by
  have hQ := cubedBase_norm_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q ^ 2) (q ^ 3) hQ (n + 1)
  have harg :
      (-a * q ^ 2) * (q ^ 3) ^ (n + 1) =
        (-(a * q ^ 2) * (q ^ 3)) * (q ^ 3) ^ n := by
    rw [pow_succ]
    ring
  have hcancel := mul_inv_cancel₀ (hreg n)
  rw [clearingProduct, hsplit]
  unfold correctedLeftTerm continuedLeftTerm continuationTail
    Entry_6_3_1_Coefficients.shiftedTail
  rw [harg]
  simp only [div_eq_mul_inv]
  calc
    (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1) *
          qPochhammerInfinity
            ((-(a * q ^ 2) * (q ^ 3)) * (q ^ 3) ^ n) (q ^ 3)) *
        (((-1 : ℂ) ^ n * a ^ (2 * n + 1) * q ^ correctedExponent n) *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1))⁻¹) =
      (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1) *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 3) (n + 1))⁻¹) *
        (((-1 : ℂ) ^ n * a ^ (2 * n + 1) * q ^ correctedExponent n) *
          qPochhammerInfinity
            ((-(a * q ^ 2) * (q ^ 3)) * (q ^ 3) ^ n) (q ^ 3)) := by
      ring
    _ = _ := by
      rw [hcancel, one_mul]

/-- The exact bridge from the corrected ordinary quotient to the pole-safe
product-tail series. -/
theorem relationToSource (a q r : ℂ)
    (hdom : printedDomain a q) (hreg : LiteralAdmissible a q) :
    clearingProduct a q * correctedLeftSeries a q =
      continuedLeftSeries a q := by
  have hq : Entry_6_4_1.chapterDomain q := by simpa [printedDomain] using hdom
  have hsum := correctedLeftTerm_summable a q hq hreg
  rw [correctedLeftSeries, continuedLeftSeries, ← hsum.tsum_mul_left]
  exact tsum_congr (clearingProduct_mul_correctedLeftTerm a q hq hreg)

private theorem clearingProduct_ne_zero (a q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) (hreg : LiteralAdmissible a q) :
    clearingProduct a q ≠ 0 := by
  have hQ := cubedBase_norm_lt_one q hq
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-a * q ^ 2) (q ^ 3) hQ
      (literalAdmissible_allPrefixes a q hreg)

/-! ## Specializing the global Entry 9.4.1 continuation -/

private theorem auxiliaryParameter_eq (a q : ℂ) (hq0 : q ≠ 0) :
    -(a / q) * (q ^ 3) = -a * q ^ 2 := by
  field_simp [hq0]

private theorem auxiliaryClearingProduct_eq (a q : ℂ) (hq0 : q ≠ 0) :
    Entry_6_3_2_Auxiliary.clearingProduct (a / q) (q ^ 3) =
      clearingProduct a q := by
  unfold Entry_6_3_2_Auxiliary.clearingProduct clearingProduct
  rw [auxiliaryParameter_eq a q hq0]

private theorem auxiliaryCoefficient_succ (a q : ℂ)
    (hq0 : q ≠ 0) (n : ℕ) :
    (-1 : ℂ) ^ (n + 1) * (a / q) ^ (2 * (n + 1)) *
        (q ^ 3) ^ RNotesQseries.triangular (n + 1) =
      -a *
        ((-1 : ℂ) ^ n * a ^ (2 * n + 1) * q ^ correctedExponent n) := by
  have hsign : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
    rw [pow_succ]
    ring
  have haPow :
      a ^ (2 * (n + 1)) = a * a ^ (2 * n + 1) := by
    rw [show 2 * (n + 1) = 1 + (2 * n + 1) by omega, pow_add, pow_one]
  have hExp :
      3 * RNotesQseries.triangular (n + 1) =
        2 * (n + 1) + correctedExponent n := by
    rw [RNotesQseries.triangular_succ]
    unfold correctedExponent
    omega
  have hqPow :
      (q ^ 3) ^ RNotesQseries.triangular (n + 1) =
        q ^ (2 * (n + 1)) * q ^ correctedExponent n := by
    rw [← pow_mul, hExp, pow_add]
  rw [hsign, div_pow, haPow, hqPow]
  field_simp [hq0]

private theorem auxiliaryContinuationTail_succ (a q : ℂ)
    (hq0 : q ≠ 0) (n : ℕ) :
    Entry_6_3_2_Auxiliary.continuationTail
        (a / q) (q ^ 3) (n + 1) =
      continuationTail a q n := by
  unfold Entry_6_3_2_Auxiliary.continuationTail continuationTail
    Entry_6_3_1_Coefficients.shiftedTail
  apply congrArg (fun z : ℂ => qPochhammerInfinity z (q ^ 3))
  rw [pow_succ]
  field_simp [hq0]
  ring

private theorem auxiliaryContinuedLeftTerm_succ (a q : ℂ)
    (hq0 : q ≠ 0) (n : ℕ) :
    Entry_6_3_2_Auxiliary.continuedLeftTerm
        (a / q) (q ^ 3) (n + 1) =
      -a * continuedLeftTerm a q n := by
  unfold Entry_6_3_2_Auxiliary.continuedLeftTerm continuedLeftTerm
  rw [auxiliaryCoefficient_succ a q hq0 n,
    auxiliaryContinuationTail_succ a q hq0 n]
  ring

private theorem auxiliaryContinuedLeftTerm_zero (a q : ℂ)
    (hq0 : q ≠ 0) :
    Entry_6_3_2_Auxiliary.continuedLeftTerm
        (a / q) (q ^ 3) 0 = clearingProduct a q := by
  calc
    Entry_6_3_2_Auxiliary.continuedLeftTerm
          (a / q) (q ^ 3) 0 =
        Entry_6_3_2_Auxiliary.clearingProduct (a / q) (q ^ 3) := by
      simp [Entry_6_3_2_Auxiliary.continuedLeftTerm,
        Entry_6_3_2_Auxiliary.continuationTail,
        Entry_6_3_1_Coefficients.shiftedTail,
        Entry_6_3_2_Auxiliary.clearingProduct]
    _ = clearingProduct a q := auxiliaryClearingProduct_eq a q hq0

private theorem auxiliaryContinuedLeftSeries_eq (a q : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) (hq0 : q ≠ 0) :
    Entry_6_3_2_Auxiliary.continuedLeftSeries (a / q) (q ^ 3) =
      clearingProduct a q - a * continuedLeftSeries a q := by
  have hQ := cubedBase_norm_lt_one q hq
  have haux := Entry_6_3_2_Auxiliary.continuedLeftTerm_summable
    (a / q) (q ^ 3) hQ
  have hcontinued := continuedLeftTerm_summable a q hq
  calc
    Entry_6_3_2_Auxiliary.continuedLeftSeries (a / q) (q ^ 3) =
        Entry_6_3_2_Auxiliary.continuedLeftTerm (a / q) (q ^ 3) 0 +
          ∑' n : ℕ,
            Entry_6_3_2_Auxiliary.continuedLeftTerm
              (a / q) (q ^ 3) (n + 1) := by
      rw [Entry_6_3_2_Auxiliary.continuedLeftSeries,
        haux.tsum_eq_zero_add]
    _ = clearingProduct a q +
          ∑' n : ℕ, (-a * continuedLeftTerm a q n) := by
      rw [auxiliaryContinuedLeftTerm_zero a q hq0]
      congr 1
      exact tsum_congr (auxiliaryContinuedLeftTerm_succ a q hq0)
    _ = clearingProduct a q - a * continuedLeftSeries a q := by
      rw [hcontinued.tsum_mul_left, continuedLeftSeries]
      ring

/-! ## The existing cubic-axis bridge -/

private theorem branch_ne_zero (q r : ℂ) (hq0 : q ≠ 0)
    (hr : r ^ 2 = q) : r ≠ 0 := by
  intro hr0
  subst r
  have : q = 0 := by simpa using hr.symm
  exact hq0 this

private theorem branch_norm_lt_one (q r : ℂ)
    (hq : Entry_6_4_1.chapterDomain q) (hr : r ^ 2 = q) :
    ‖r‖ < 1 := by
  have hsq : ‖r‖ ^ 2 < 1 := by
    rw [← norm_pow, hr]
    exact hq
  nlinarith [norm_nonneg r]

private theorem r_mul_auxMainTerm_eq_correctedRightTerm
    (a q r : ℂ) (hr : r ^ 2 = q) (n : ℕ) :
    r * Entry_6_3_4_Auxiliary.mainTerm (a * r) (r ^ 3) n =
      correctedRightTerm a q n := by
  have htwotri :
      2 * Entry_6_4_1.triangularExponent (1 + 3 * n) =
        (1 + 3 * n) ^ 2 + (1 + 3 * n) := by
    have htri := RNotesQseries.two_mul_triangular (1 + 3 * n)
    have hexp2 : 2 * Entry_6_4_1.triangularExponent (1 + 3 * n) =
        (1 + 3 * n) * (1 + 3 * n + 1) := by
      simpa [Entry_6_4_1.triangularExponent, RNotesQseries.triangular] using htri
    have hsq : (1 + 3 * n) * (1 + 3 * n + 1) =
        (1 + 3 * n) ^ 2 + (1 + 3 * n) := by
      ring_nf
    rw [hexp2, hsq]
  have hexp :
      1 + (3 * n + 1) + 3 * (3 * n ^ 2 + 2 * n) =
        2 * Entry_6_4_1.triangularExponent (1 + 3 * n) := by
    nlinarith [htwotri]
  have hrcombine :
      r * r ^ (3 * n + 1) * r ^ (3 * (3 * n ^ 2 + 2 * n)) =
        r ^ (2 * Entry_6_4_1.triangularExponent (1 + 3 * n)) := by
    calc
      r * r ^ (3 * n + 1) * r ^ (3 * (3 * n ^ 2 + 2 * n)) =
          r ^ (1 + (3 * n + 1) + 3 * (3 * n ^ 2 + 2 * n)) := by
        have h1 : r * r ^ (3 * n + 1) = r ^ (1 + (3 * n + 1)) := by
          rw [show (1 : ℕ) + (3 * n + 1) = 3 * n + 1 + 1 by ring_nf,
            pow_succ]
          ring_nf
        rw [h1]
        rw [pow_add]
        ring_nf
      _ = _ := by rw [hexp]
  have hmonomial :
      r * (a * r) ^ (3 * n + 1) * (r ^ 3) ^ (3 * n ^ 2 + 2 * n) =
        Entry_6_4_1.psiTerm a q (1 + 3 * n) := by
    calc
      r * (a * r) ^ (3 * n + 1) *
            (r ^ 3) ^ (3 * n ^ 2 + 2 * n) =
          a ^ (3 * n + 1) *
            (r * r ^ (3 * n + 1) *
              r ^ (3 * (3 * n ^ 2 + 2 * n))) := by
        rw [mul_pow, ← pow_mul]
        ring
      _ = a ^ (3 * n + 1) *
          r ^ (2 * Entry_6_4_1.triangularExponent (1 + 3 * n)) := by
        rw [hrcombine]
      _ = a ^ (3 * n + 1) *
          q ^ Entry_6_4_1.triangularExponent (1 + 3 * n) := by
        rw [show r ^ (2 * Entry_6_4_1.triangularExponent (1 + 3 * n)) =
            (r ^ 2) ^ Entry_6_4_1.triangularExponent (1 + 3 * n) by
          rw [pow_mul],
          hr]
      _ = Entry_6_4_1.psiTerm a q (1 + 3 * n) := by
        simp [Entry_6_4_1.psiTerm, Entry_6_4_1.triangularExponent]
        ring_nf
        <;> simp
  have hrcombineFactor :
      r * r ^ (3 * (2 * n + 1)) = r ^ (2 * (3 * n + 2)) := by
    rw [show (2 : ℕ) * (3 * n + 2) = 3 * (2 * n + 1) + 1 by ring_nf,
      pow_succ]
    ring_nf
  have hfactor :
      (a * r) * (r ^ 3) ^ (2 * n + 1) =
        a * q ^ (3 * n + 2) := by
    calc
      (a * r) * (r ^ 3) ^ (2 * n + 1) =
          a * (r * r ^ (3 * (2 * n + 1))) := by
        rw [← pow_mul]
        ring
      _ = a * r ^ (2 * (3 * n + 2)) := by
        rw [hrcombineFactor]
      _ = a * q ^ (3 * n + 2) := by
        rw [pow_mul, hr]
  rw [correctedRightTerm_eq_factored]
  unfold Entry_6_3_4_Auxiliary.mainTerm
    Entry_6_3_4_Auxiliary.mainExponent
  calc
    r * ((a * r) ^ (3 * n + 1) *
          (r ^ 3) ^ (3 * n ^ 2 + 2 * n) *
            (1 - (a * r) * (r ^ 3) ^ (2 * n + 1))) =
        (r * (a * r) ^ (3 * n + 1) *
          (r ^ 3) ^ (3 * n ^ 2 + 2 * n)) *
            (1 - (a * r) * (r ^ 3) ^ (2 * n + 1)) := by ring
    _ = Entry_6_4_1.psiTerm a q (1 + 3 * n) *
        (1 - a * q ^ (3 * n + 2)) := by
      rw [hmonomial, hfactor]

private theorem r_mul_auxMainSeries_eq_correctedRightSeries
    (a q r : ℂ) (hq : Entry_6_4_1.chapterDomain q)
    (hr : r ^ 2 = q) (hr0 : r ≠ 0) :
    r * Entry_6_3_4_Auxiliary.mainSeries (a * r) (r ^ 3) =
      correctedRightSeries a q := by
  have hright := correctedRightTerm_summable a q hq
  have hmain : Summable (Entry_6_3_4_Auxiliary.mainTerm (a * r) (r ^ 3)) := by
    have hscaled := hright.mul_left r⁻¹
    apply hscaled.congr
    intro n
    rw [← r_mul_auxMainTerm_eq_correctedRightTerm a q r hr n]
    field_simp [hr0]
  rw [Entry_6_3_4_Auxiliary.mainSeries, correctedRightSeries,
    ← hmain.tsum_mul_left]
  exact tsum_congr (r_mul_auxMainTerm_eq_correctedRightTerm a q r hr)

private theorem auxiliaryPartialTheta_eq_one_sub
    (a q r : ℂ) (hq : Entry_6_4_1.chapterDomain q)
    (hr : r ^ 2 = q) (hq0 : q ≠ 0) :
    Entry_6_3_2_Auxiliary.partialThetaSeries (a / q) (q ^ 3) =
      1 - a * correctedRightSeries a q := by
  have hr0 := branch_ne_zero q r hq0 hr
  have hrlt := branch_norm_lt_one q r hq hr
  have hr3lt : ‖r ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hrlt (by norm_num)
  have hr30 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr0
  have harg : (a * r) / (r ^ 3) = a / q := by
    rw [← hr]
    field_simp [hr0]
  have hbase : Entry_6_3_4_Auxiliary.squaredBase (r ^ 3) = q ^ 3 := by
    unfold Entry_6_3_4_Auxiliary.squaredBase
    calc
      (r ^ 3) ^ 2 = (r ^ 2) ^ 3 := by ring
      _ = q ^ 3 := by rw [hr]
  have haxis :=
    Entry_6_3_4_Auxiliary.partialTheta_a_div_q_eq_one_sub_a_mul_main
      (a * r) (r ^ 3) hr3lt hr30
  rw [harg, hbase] at haxis
  have hmain :=
    r_mul_auxMainSeries_eq_correctedRightSeries a q r hq hr hr0
  calc
    Entry_6_3_2_Auxiliary.partialThetaSeries (a / q) (q ^ 3) =
        1 - (a * r) *
          Entry_6_3_4_Auxiliary.mainSeries (a * r) (r ^ 3) := haxis
    _ = 1 - a *
        (r * Entry_6_3_4_Auxiliary.mainSeries (a * r) (r ^ 3)) := by
      ring
    _ = 1 - a * correctedRightSeries a q := by
      rw [hmain]

/-! ## Zero endpoints -/

private theorem continuedLeftTerm_a_zero (q : ℂ) (n : ℕ) :
    continuedLeftTerm 0 q n = 0 := by
  simp [continuedLeftTerm]

private theorem correctedRightTerm_a_zero (q : ℂ) (n : ℕ) :
    correctedRightTerm 0 q n = 0 := by
  simp [correctedRightTerm, Entry_6_4_1.psiTerm]

private theorem correctedStatement_a_zero (q : ℂ) : correctedStatement 0 q := by
  have hleft : continuedLeftSeries 0 q = 0 := by
    rw [continuedLeftSeries]
    calc
      (∑' n : ℕ, continuedLeftTerm 0 q n) =
          ∑' n : ℕ, (0 : ℂ) :=
        tsum_congr (continuedLeftTerm_a_zero q)
      _ = 0 := tsum_zero
  have hright : correctedRightSeries 0 q = 0 := by
    rw [correctedRightSeries]
    calc
      (∑' n : ℕ, correctedRightTerm 0 q n) =
          ∑' n : ℕ, (0 : ℂ) :=
        tsum_congr (correctedRightTerm_a_zero q)
      _ = 0 := tsum_zero
  rw [correctedStatement, hleft, hright]
  ring

private theorem continuedLeftTerm_q_zero (a : ℂ) (n : ℕ) :
    continuedLeftTerm a 0 n = 0 := by
  unfold continuedLeftTerm
  rw [zero_pow (ne_of_gt (correctedExponent_pos n))]
  ring

private theorem psiTerm_residue_one_q_zero (a : ℂ) (n : ℕ) :
    Entry_6_4_1.psiTerm a 0 (1 + 3 * n) = 0 := by
  have hpos : 0 < Entry_6_4_1.triangularExponent (1 + 3 * n) := by
    rw [show 1 + 3 * n = 3 * n + 1 by omega,
      Entry_6_4_1.triangularExponent_succ]
    omega
  unfold Entry_6_4_1.psiTerm
  change a ^ (1 + 3 * n) *
      (0 : ℂ) ^ Entry_6_4_1.triangularExponent (1 + 3 * n) = 0
  rw [zero_pow (ne_of_gt hpos)]
  ring

private theorem correctedRightTerm_q_zero (a : ℂ) (n : ℕ) :
    correctedRightTerm a 0 n = 0 := by
  rw [correctedRightTerm_eq_factored,
    psiTerm_residue_one_q_zero a n]
  ring

private theorem correctedStatement_q_zero (a : ℂ) : correctedStatement a 0 := by
  have hleft : continuedLeftSeries a 0 = 0 := by
    rw [continuedLeftSeries]
    calc
      (∑' n : ℕ, continuedLeftTerm a 0 n) =
          ∑' n : ℕ, (0 : ℂ) :=
        tsum_congr (continuedLeftTerm_q_zero a)
      _ = 0 := tsum_zero
  have hright : correctedRightSeries a 0 = 0 := by
    rw [correctedRightSeries]
    calc
      (∑' n : ℕ, correctedRightTerm a 0 n) =
          ∑' n : ℕ, (0 : ℂ) :=
        tsum_congr (correctedRightTerm_q_zero a)
      _ = 0 := tsum_zero
  rw [correctedStatement, hleft, hright]
  ring

/-! ## Corrected theorem and ordinary regular locus -/

/-- Pole-safe corrected Entry 6.4.4 on the complete source disk and branch
condition.  No additional restriction on `a` is used. -/
theorem correctedIdentity (a q r : ℂ) (hdom : printedDomain a q)
    (hr : r ^ 2 = q) :
    correctedStatement a q := by
  have hq : Entry_6_4_1.chapterDomain q := by simpa [printedDomain] using hdom
  by_cases hq0 : q = 0
  · have hq0' : (r : ℂ) ^ 2 = 0 := by
      simpa [pow_two, hq0] using hr
    subst q
    exact hq0'.symm ▸ correctedStatement_q_zero a
  · by_cases ha : a = 0
    · subst a
      exact correctedStatement_a_zero q
    · have hQ := cubedBase_norm_lt_one q hq
      have haux :=
        Entry_6_3_2_Auxiliary.correctedIdentity (a / q) (q ^ 3) hQ
      rw [Entry_6_3_2_Auxiliary.correctedStatement] at haux
      have hleft := auxiliaryContinuedLeftSeries_eq a q hq hq0
      have hprod := auxiliaryClearingProduct_eq a q hq0
      have htheta := auxiliaryPartialTheta_eq_one_sub a q r hq hr hq0
      rw [hleft, hprod, htheta] at haux
      rw [correctedStatement]
      apply mul_left_cancel₀ ha
      linear_combination -haux

/-- On the exact denominator-regular locus, the corrected product-tail theorem
recovers the ordinary corrected quotient, whose right side is exactly the
right side printed by Andrews--Berndt.  The existing `literalStatement` is not
used because its left exponent is the false `(3n+1)` variant. -/
theorem regularLocusIdentity (a q r : ℂ)
    (hdom : printedDomain a q) (hr : r ^ 2 = q)
    (hreg : LiteralAdmissible a q) :
    correctedLiteralStatement a q := by
  have hq : Entry_6_4_1.chapterDomain q := by simpa [printedDomain] using hdom
  have hprod := clearingProduct_ne_zero a q hq hreg
  have hbridge := relationToSource a q r hdom hreg
  have hcorrected := correctedIdentity a q r hdom hr
  rw [correctedStatement] at hcorrected
  have hrhs := correctedRightSeries_eq_sourceRHS a q hq
  rw [correctedLiteralStatement]
  apply mul_left_cancel₀ hprod
  calc
    clearingProduct a q * correctedLeftSeries a q =
        continuedLeftSeries a q := hbridge
    _ = clearingProduct a q * correctedRightSeries a q := hcorrected
    _ = clearingProduct a q *
        ((1 / 2 : ℂ) * rightMainSeries a q -
          (1 / 2 : ℂ) *
            (Entry_6_4_1.psi a q -
              3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9))) := by
      rw [hrhs]

end

end RNotes.PartII.Chapter06.Entry_6_4_4


