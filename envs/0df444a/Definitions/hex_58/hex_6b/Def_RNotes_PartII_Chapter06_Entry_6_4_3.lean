-- Prove2me | Definitions.hex_58.hex_6b.Def_RNotes_PartII_Chapter06_Entry_6_4_3
-- name    : RNotes_PartII_Chapter06_Entry_6_4_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:01:39.523766+00:00
-- url     : https://prove2.me/theorems/586b2c36-c19b-5583-b2d1-02b8c9b71d8c
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_4_3
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_4_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 91 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_4_3 of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_29.hex_13.Def_RNotes_PartII_Chapter06_Entry_6_4_1
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Definitions.hex_41.hex_bd.Def_RNotes_PartII_Chapter01_RogersFineReciprocalEndpoint
import Definitions.hex_85.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_3_2_Auxiliary
import Definitions.hex_63.hex_26.Def_RNotes_PartII_Chapter06_Entry_6_4_2

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.4.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.4.3
(notebook page 38), is printed on pages 130--131 and occupies one-based
full-volume PDF pages 138--139 in the sealed source used for this pass.

Source metadata:

* source ID: `AB-LN-P2-C06-ENTRY-06.04.03-P01`;
* source kind: q-hypergeometric identity with a finite q-Pochhammer
  denominator;
* literal variables and ranges: `a, q` are complex, every displayed index
  is `n >= 0`, the denominator is `(-a*q; q^3)_(n+1)`, and the exponents are
  retained as the printed integer expressions `n(3n+1)/2` and
  `3n(3n+1)/2`;
* literal condition: `printedDomain` records the adjacent Chapter 6
  convention `|q| < 1`, with no printed restriction on `a`.  The separate
  `LiteralAdmissible` predicate records the nonvanishing condition needed
  for an ordinary quotient reading of the finite denominator;
* ambiguity/correction/omission status: the source display is transcribed
  literally, including its total finite-product length `n+1`.  The regular-locus theorem retains the printed formula; a product-tail
  continuation repairs the omitted denominator domain without changing its exponents.

The `psi` declaration is inherited from Entry 6.4.1.  This file proves the regular quotient identity and its pole-safe
product-tail continuation, with an exact bridge between them.
-/

namespace RNotes.PartII.Chapter06.Entry_6_4_3

open RNotes
open scoped BigOperators

noncomputable section

def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.04.03-P01"

/-- The Chapter 6 disk condition used by the source context. -/
def printedDomain (a q : ℂ) : Prop :=
  Entry_6_4_1.printedDomain a q

/-- Ordinary quotient regularity for the finite denominator in the display. -/
def LiteralAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    Upstream.finiteQPoch (-a * q) (q ^ 3) (n + 1) ≠ 0

/-- The literal left summand of Entry 6.4.3. -/
noncomputable def literalLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) *
      q ^ (n * (3 * n + 1) / 2) /
    Upstream.finiteQPoch (-a * q) (q ^ 3) (n + 1)

noncomputable def literalLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a q n

/-- The first series on the right side of Entry 6.4.3. -/
noncomputable def rightMainTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (3 * n) * q ^ (3 * n * (3 * n + 1) / 2) *
    (1 - a ^ 2 * q ^ (6 * n + 3))

noncomputable def rightMainSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightMainTerm a q n

/-- Entry 6.4.3 exactly as displayed on the source pages. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  literalLeftSeries a q =
    (1 / 2 : ℂ) * rightMainSeries a q +
      (1 / 2 : ℂ) *
        (Entry_6_4_1.psi a q -
          3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9))

/-! ## Finite residue bridge

The first right-hand series is the difference of the residue-0 and
residue-2 rows of `psi`.  This algebraic term identity is independent of the
unilateral transformation and supplies the residue regrouping used in
both the regular-locus capstone and its product-tail continuation.
-/

theorem rightMainTerm_eq_psi_residue_difference (a q : ℂ) (n : ℕ) :
    rightMainTerm a q n =
      Entry_6_4_1.psiTerm a q (3 * n) -
        Entry_6_4_1.psiTerm a q (2 + 3 * n) := by
  have htri : Entry_6_4_1.triangularExponent (2 + 3 * n) =
      Entry_6_4_1.triangularExponent (3 * n) + (6 * n + 3) := by
    calc
      Entry_6_4_1.triangularExponent (2 + 3 * n) =
          Entry_6_4_1.triangularExponent (3 * n + 1 + 1) := by
            congr 1
            omega
      _ = Entry_6_4_1.triangularExponent (3 * n + 1) + (3 * n + 2) := by
        rw [Entry_6_4_1.triangularExponent_succ]
      _ = (Entry_6_4_1.triangularExponent (3 * n) + (3 * n + 1)) +
          (3 * n + 2) := by
        rw [Entry_6_4_1.triangularExponent_succ]
      _ = Entry_6_4_1.triangularExponent (3 * n) + (6 * n + 3) := by
        omega
  have hExp : (3 * n + 2) * (3 * n + 2 + 1) / 2 =
      3 * n * (3 * n + 1) / 2 + (6 * n + 3) := by
    simpa [Entry_6_4_1.triangularExponent, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using htri
  rw [rightMainTerm, Entry_6_4_1.psiTerm, Entry_6_4_1.psiTerm]
  rw [show (2 + 3 * n) = 3 * n + 2 by omega]
  rw [pow_add, hExp]
  ring

/-- The printed disk does not make the displayed ordinary quotient defined.
At `a = -2` and `q = 1/2`, the length-two finite product has first factor
`1 - 1 = 0`.  This records the omitted denominator premise without
refuting the displayed identity at its regular points. -/
theorem printedDomain_does_not_imply_literalAdmissible :
    printedDomain (-2) (1 / 2 : ℂ) ∧
      ¬ LiteralAdmissible (-2) (1 / 2 : ℂ) := by
  constructor
  · norm_num [printedDomain, Entry_6_4_1.printedDomain,
      Entry_6_4_1.chapterDomain, Complex.norm_real]
  · intro hreg
    have hbad := hreg 1
    norm_num [LiteralAdmissible, Upstream.finiteQPoch,
      RNotesQseries.qPoch] at hbad

open Entry_6_4_1
open Filter Topology

private theorem norm_q_cube_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 3‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private theorem literalDenominatorAdmissible
    (a q : ℂ) (hreg : LiteralAdmissible a q) :
    Chapter01.RogersFine.DenominatorAdmissible (-(a * q)) (q ^ 3) := by
  intro n
  cases n with
  | zero => simp
  | succ n =>
      simpa only [neg_mul, Nat.succ_eq_add_one] using hreg n

/-! ### The reciprocal-endpoint normal form -/

private noncomputable def normalizedLeftTerm
    (x Q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * x ^ (2 * n) *
      Q ^ Chapter01.Entry_1_6_1.backwardTriangular n /
    Upstream.finiteQPoch (-x) Q (n + 1)

private noncomputable def normalizedLeftSeries (x Q : ℂ) : ℂ :=
  ∑' n : ℕ, normalizedLeftTerm x Q n

private noncomputable def normalizedTargetTerm
    (x Q : ℂ) (n : ℕ) : ℂ :=
  x ^ (3 * n) *
      Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) -
    x ^ (3 * n + 1) *
      Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + 2 * n)

private noncomputable def normalizedTargetSeries (x Q : ℂ) : ℂ :=
  ∑' n : ℕ, normalizedTargetTerm x Q n

private theorem backwardTriangular_succ (n : ℕ) :
    Chapter01.Entry_1_6_1.backwardTriangular (n + 1) =
      Chapter01.Entry_1_6_1.backwardTriangular n + n := by
  have hprev := Chapter01.Entry_1_6_1.backwardTriangular_add n
  have hnext := Chapter01.Entry_1_6_1.backwardTriangular_add (n + 1)
  have htri := RNotesQseries.triangular_succ n
  change RNotesQseries.triangular (n + 1) =
    RNotesQseries.triangular n + (n + 1) at htri
  omega

private theorem two_mul_backwardTriangular (n : ℕ) :
    2 * Chapter01.Entry_1_6_1.backwardTriangular n = n * (n - 1) := by
  cases n with
  | zero => simp [Chapter01.Entry_1_6_1.backwardTriangular]
  | succ n =>
      simpa [Chapter01.Entry_1_6_1.backwardTriangular,
        RNotesQseries.triangular, Nat.mul_comm] using
        RNotesQseries.two_mul_triangular n

private theorem literalExponent_eq_normalized (n : ℕ) :
    n * (3 * n + 1) / 2 =
      2 * n + 3 * Chapter01.Entry_1_6_1.backwardTriangular n := by
  rw [← Entry_6_3_2_Auxiliary.partialThetaExponent_eq_printed]
  unfold Entry_6_3_2_Auxiliary.partialThetaExponent
  rw [← Chapter01.Entry_1_6_1.backwardTriangular_add n]
  have htwo : 2 * Chapter01.Entry_1_6_1.backwardTriangular n =
      n * (n - 1) := two_mul_backwardTriangular n
  have hsq : n ^ 2 = n + n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
        simp
        ring
  nlinarith

private theorem triangular_three_mul_eq_normalized (n : ℕ) :
    Entry_6_4_1.triangularExponent (3 * n) =
      9 * Chapter01.Entry_1_6_1.backwardTriangular n + 6 * n := by
  change RNotesQseries.triangular (3 * n) =
    9 * Chapter01.Entry_1_6_1.backwardTriangular n + 6 * n
  have hback := Chapter01.Entry_1_6_1.backwardTriangular_add n
  have htri := RNotesQseries.two_mul_triangular n
  have htri3 := RNotesQseries.two_mul_triangular (3 * n)
  nlinarith

private theorem normalizedTargetTerm_eq_factored
    (x Q : ℂ) (n : ℕ) :
    normalizedTargetTerm x Q n =
      x ^ (3 * n) *
        Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) *
        (1 - x * Q ^ n) := by
  unfold normalizedTargetTerm
  rw [show 3 * Chapter01.Entry_1_6_1.backwardTriangular n + 2 * n =
      (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) + n by omega,
    pow_add]
  rw [show 3 * n + 1 = (3 * n) + 1 by omega, pow_add, pow_one]
  ring

private theorem literalLeftTerm_eq_normalized
    (a q : ℂ) (n : ℕ) :
    literalLeftTerm a q n =
      normalizedLeftTerm (a * q) (q ^ 3) n := by
  rw [literalLeftTerm, normalizedLeftTerm]
  rw [show -a * q = -(a * q) by ring]
  rw [literalExponent_eq_normalized, pow_add, mul_pow]
  rw [show (q ^ 3) ^ Chapter01.Entry_1_6_1.backwardTriangular n =
      q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n) by
        rw [← pow_mul]]
  ring

private noncomputable def targetTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Entry_6_4_1.psiTerm a q (3 * n) -
    Entry_6_4_1.psiTerm a q (1 + 3 * n)

private noncomputable def targetSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, targetTerm a q n

private theorem targetTerm_eq_factored (a q : ℂ) (n : ℕ) :
    targetTerm a q n =
      a ^ (3 * n) * q ^ Entry_6_4_1.triangularExponent (3 * n) *
        (1 - a * q ^ (3 * n + 1)) := by
  rw [targetTerm]
  rw [show 1 + 3 * n = 3 * n + 1 by omega]
  change
    a ^ (3 * n) * q ^ Entry_6_4_1.triangularExponent (3 * n) -
      a ^ (3 * n + 1) *
        q ^ Entry_6_4_1.triangularExponent (3 * n + 1) = _
  rw [Entry_6_4_1.triangularExponent_succ, pow_add, pow_add, pow_one]
  ring

private theorem targetTerm_eq_normalized (a q : ℂ) (n : ℕ) :
    targetTerm a q n =
      normalizedTargetTerm (a * q) (q ^ 3) n := by
  rw [targetTerm_eq_factored, normalizedTargetTerm_eq_factored,
    triangular_three_mul_eq_normalized]
  have hxpow :
      (a * q) ^ (3 * n) = a ^ (3 * n) * q ^ (3 * n) := by
    rw [mul_pow]
  have hQpow :
      (q ^ 3) ^
          (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) =
        q ^ (9 * Chapter01.Entry_1_6_1.backwardTriangular n + 3 * n) := by
    rw [← pow_mul]
    congr 1
    ring
  have hfactor :
      (a * q) * (q ^ 3) ^ n = a * q ^ (3 * n + 1) := by
    rw [← pow_mul, pow_add, pow_one]
    ring
  rw [hxpow, hQpow, hfactor]
  rw [show
      q ^ (9 * Chapter01.Entry_1_6_1.backwardTriangular n + 6 * n) =
        q ^ (3 * n) *
          q ^ (9 * Chapter01.Entry_1_6_1.backwardTriangular n + 3 * n) by
    rw [← pow_add]
    congr 1
    ring]
  ring

private theorem literalLeftSeries_eq_normalized (a q : ℂ) :
    literalLeftSeries a q = normalizedLeftSeries (a * q) (q ^ 3) := by
  rw [literalLeftSeries, normalizedLeftSeries]
  exact tsum_congr (literalLeftTerm_eq_normalized a q)

private theorem targetSeries_eq_normalized (a q : ℂ) :
    targetSeries a q = normalizedTargetSeries (a * q) (q ^ 3) := by
  rw [targetSeries, normalizedTargetSeries]
  exact tsum_congr (targetTerm_eq_normalized a q)

/-! ### Denominator shifts and convergence -/

private theorem finiteQPoch_neg_succ_head
    (x Q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (-x) Q (n + 1) =
      (1 + x) * Upstream.finiteQPoch (-(x * Q)) Q n := by
  simpa only [sub_neg_eq_add, neg_mul] using
    (finiteQPoch_succ_head (-x) Q n)

private theorem finiteQPoch_neg_shift_cancellation
    (x Q : ℂ) (n : ℕ) :
    (1 + x) * Upstream.finiteQPoch (-(x * Q)) Q n =
      (1 + x * Q ^ n) * Upstream.finiteQPoch (-x) Q n := by
  simpa only [sub_neg_eq_add, neg_mul] using
    (finiteQPoch_parameter_shift (-x) Q n)

private theorem shiftedDenominatorAdmissible
    (x Q : ℂ)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) :
    Chapter01.RogersFine.DenominatorAdmissible (-(x * Q)) Q := by
  intro n
  simpa only [neg_mul] using
    (finiteQPoch_shift_ne_zero (-x) Q hden n)

private theorem one_add_ne_zero_of_admissible
    (x Q : ℂ)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) :
    1 + x ≠ 0 := by
  have h := hden 1
  simpa [Upstream.finiteQPoch_succ] using h

private theorem normalizedLeftTerm_summable
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) :
    Summable (normalizedLeftTerm x Q) := by
  have hinf := qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-x) Q hQ hden
  obtain ⟨C, hC⟩ := Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (-x) Q hQ hinf
  have hbase := Chapter01.EntirePochSeries.summable_pow_mul_triangular
    (‖x‖ ^ 2) Q (pow_nonneg (norm_nonneg x) 2) hQ
  have hmajor : Summable (fun n : ℕ =>
      (C * ‖x‖ ^ 2) *
        ((‖x‖ ^ 2) ^ n *
          ‖Q ^ RNotesQseries.triangular n‖)) :=
    hbase.mul_left (C * ‖x‖ ^ 2)
  have htail : Summable (fun n : ℕ => normalizedLeftTerm x Q (n + 1)) := by
    apply hmajor.of_norm_bounded
    intro n
    have hB :
        Chapter01.Entry_1_6_1.backwardTriangular (n + 1) =
          RNotesQseries.triangular n := by
      rw [backwardTriangular_succ,
        Chapter01.Entry_1_6_1.backwardTriangular_add]
    have hxpow :
        ‖x‖ ^ (2 * (n + 1)) =
          ‖x‖ ^ 2 * (‖x‖ ^ 2) ^ n := by
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, pow_mul]
    simp only [normalizedLeftTerm, div_eq_mul_inv, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow]
    rw [hB, hxpow]
    have hpoch : ‖(Upstream.finiteQPoch (-x) Q (n + 2))⁻¹‖ ≤ C :=
      hC (n + 2)
    calc
      _ =
          (‖x‖ ^ 2 * (‖x‖ ^ 2) ^ n *
              ‖Q‖ ^ RNotesQseries.triangular n) *
            ‖(Upstream.finiteQPoch (-x) Q (n + 2))⁻¹‖ :=
        by ring
      _ ≤
          (‖x‖ ^ 2 * (‖x‖ ^ 2) ^ n *
              ‖Q‖ ^ RNotesQseries.triangular n) * C :=
        by
          exact mul_le_mul_of_nonneg_left hpoch (by positivity)
      _ =
          ‖x‖ ^ 2 * (‖x‖ ^ 2) ^ n *
            ‖Q‖ ^ RNotesQseries.triangular n * C :=
        by ring
      _ =
          (C * ‖x‖ ^ 2) *
            ((‖x‖ ^ 2) ^ n *
              ‖Q‖ ^ RNotesQseries.triangular n) :=
        by ring
  exact (summable_nat_add_iff 1).1 htail

private theorem triangular_le_normalizedTargetFirst (n : ℕ) :
    RNotesQseries.triangular n ≤
      3 * Chapter01.Entry_1_6_1.backwardTriangular n + n := by
  have hback := Chapter01.Entry_1_6_1.backwardTriangular_add n
  omega

private theorem triangular_le_normalizedTargetSecond (n : ℕ) :
    RNotesQseries.triangular n ≤
      3 * Chapter01.Entry_1_6_1.backwardTriangular n + 2 * n := by
  have hback := Chapter01.Entry_1_6_1.backwardTriangular_add n
  omega

private theorem normalizedTargetTerm_summable
    (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (normalizedTargetTerm x Q) := by
  have hbase := Chapter01.EntirePochSeries.summable_pow_mul_triangular
    (‖x‖ ^ 3) Q (pow_nonneg (norm_nonneg x) 3) hQ
  have hfirst : Summable (fun n : ℕ =>
      x ^ (3 * n) *
        Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n)) := by
    apply hbase.of_norm_bounded
    intro n
    have hqpow := pow_le_pow_of_le_one (norm_nonneg Q) hQ.le
      (triangular_le_normalizedTargetFirst n)
    simp only [norm_mul, norm_pow]
    calc
      ‖x‖ ^ (3 * n) *
          ‖Q‖ ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) ≤
        ‖x‖ ^ (3 * n) *
          ‖Q‖ ^ RNotesQseries.triangular n := by
            gcongr
      _ = (‖x‖ ^ 3) ^ n *
          ‖Q‖ ^ RNotesQseries.triangular n := by
            rw [pow_mul]
  have hsecondMajor := hbase.mul_left ‖x‖
  have hsecond : Summable (fun n : ℕ =>
      x ^ (3 * n + 1) *
        Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + 2 * n)) := by
    apply hsecondMajor.of_norm_bounded
    intro n
    have hqpow := pow_le_pow_of_le_one (norm_nonneg Q) hQ.le
      (triangular_le_normalizedTargetSecond n)
    simp only [norm_mul, norm_pow]
    calc
      ‖x‖ ^ (3 * n + 1) *
          ‖Q‖ ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + 2 * n) ≤
        ‖x‖ ^ (3 * n + 1) *
          ‖Q‖ ^ RNotesQseries.triangular n := by
            gcongr
      _ = ‖x‖ *
          ((‖x‖ ^ 3) ^ n *
            ‖Q‖ ^ RNotesQseries.triangular n) := by
            rw [pow_add, pow_one, pow_mul]
            ring
  first | exact hfirst.sub hsecond | (have hsimpa_aux := hfirst.sub hsecond; simp [normalizedTargetTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hfirst.sub hsecond; simp [normalizedTargetTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta normalizedTargetTerm; simpa [normalizedTargetTerm] using hfirst.sub hsecond) | simpa [normalizedTargetTerm] using hfirst.sub hsecond

/-- Absolute convergence of the literal quotient row. -/
theorem literalLeftTerm_summable
    (a q : ℂ) (hq : chapterDomain q)
    (hreg : LiteralAdmissible a q) :
    Summable (literalLeftTerm a q) := by
  have hQ := norm_q_cube_lt_one q hq
  have hden := literalDenominatorAdmissible a q hreg
  have hs := normalizedLeftTerm_summable (a * q) (q ^ 3) hQ hden
  apply hs.congr
  intro n
  exact (literalLeftTerm_eq_normalized a q n).symm

private theorem injective_three_mul :
    Function.Injective (fun n : ℕ => 3 * n) := by
  intro m n h
  exact (Nat.mul_right_inj (show (3 : ℕ) ≠ 0 from by norm_num)).mp h

private theorem injective_one_add_three_mul :
    Function.Injective (fun n : ℕ => 1 + 3 * n) := by
  intro m n h
  have h1 : 3 * m = 3 * n := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add] using h
  exact (Nat.mul_right_inj (show (3 : ℕ) ≠ 0 from by norm_num)).mp h1

private theorem injective_two_add_three_mul :
    Function.Injective (fun n : ℕ => 2 + 3 * n) := by
  intro m n h
  have h1 : 3 * m = 3 * n := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add] using h
  exact (Nat.mul_right_inj (show (3 : ℕ) ≠ 0 from by norm_num)).mp h1

/-- Absolute convergence of the first printed right row. -/
theorem rightMainTerm_summable
    (a q : ℂ) (hq : chapterDomain q) :
    Summable (rightMainTerm a q) := by
  have hs := Entry_6_4_1.psiTerm_summable a q hq
  have h0 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (3 * n)) :=
    hs.comp_injective injective_three_mul
  have h2 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (2 + 3 * n)) :=
    hs.comp_injective injective_two_add_three_mul
  apply (h0.sub h2).congr
  intro n
  exact (rightMainTerm_eq_psi_residue_difference a q n).symm

private theorem targetTerm_summable
    (a q : ℂ) (hq : chapterDomain q) :
    Summable (targetTerm a q) := by
  have hs := Entry_6_4_1.psiTerm_summable a q hq
  have h0 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (3 * n)) :=
    hs.comp_injective injective_three_mul
  have h1 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (1 + 3 * n)) :=
    hs.comp_injective injective_one_add_three_mul
  first | exact h0.sub h1 | (have hsimpa_aux := h0.sub h1; simp [targetTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h0.sub h1; simp [targetTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta targetTerm; simpa [targetTerm] using h0.sub h1) | simpa [targetTerm] using h0.sub h1

/-! ### Residue decomposition of the printed right side -/

theorem rightMainSeries_eq_residue_zero_sub_two
    (a q : ℂ) (hq : chapterDomain q) :
    rightMainSeries a q =
      (∑' n : ℕ, Entry_6_4_1.psiTerm a q (3 * n)) -
        ∑' n : ℕ, Entry_6_4_1.psiTerm a q (2 + 3 * n) := by
  have hs := Entry_6_4_1.psiTerm_summable a q hq
  have h0 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (3 * n)) :=
    hs.comp_injective injective_three_mul
  have h2 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (2 + 3 * n)) :=
    hs.comp_injective injective_two_add_three_mul
  rw [rightMainSeries]
  calc
    (∑' n : ℕ, rightMainTerm a q n) =
        ∑' n : ℕ,
          (Entry_6_4_1.psiTerm a q (3 * n) -
            Entry_6_4_1.psiTerm a q (2 + 3 * n)) :=
      tsum_congr (rightMainTerm_eq_psi_residue_difference a q)
    _ = _ := h0.tsum_sub h2

private theorem targetSeries_eq_residue_zero_sub_one
    (a q : ℂ) (hq : chapterDomain q) :
    targetSeries a q =
      (∑' n : ℕ, Entry_6_4_1.psiTerm a q (3 * n)) -
        ∑' n : ℕ, Entry_6_4_1.psiTerm a q (1 + 3 * n) := by
  have hs := Entry_6_4_1.psiTerm_summable a q hq
  have h0 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (3 * n)) :=
    hs.comp_injective injective_three_mul
  have h1 : Summable (fun n : ℕ => Entry_6_4_1.psiTerm a q (1 + 3 * n)) :=
    hs.comp_injective injective_one_add_three_mul
  rw [targetSeries]
  unfold targetTerm
  exact h0.tsum_sub h1

private theorem psi_eq_residue_sum
    (a q : ℂ) (hq : chapterDomain q) :
    Entry_6_4_1.psi a q =
      (∑' n : ℕ, Entry_6_4_1.psiTerm a q (3 * n)) +
      (∑' n : ℕ, Entry_6_4_1.psiTerm a q (1 + 3 * n)) +
      (∑' n : ℕ, Entry_6_4_1.psiTerm a q (2 + 3 * n)) := by
  have hs := Entry_6_4_1.psiTerm_summable a q hq
  rw [Entry_6_4_1.psi]
  rw [Nat.sumByResidueClasses hs 3]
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

private theorem residueOneSeries_eq
    (a q : ℂ) (hq : chapterDomain q) :
    (∑' n : ℕ, Entry_6_4_1.psiTerm a q (1 + 3 * n)) =
      (a * q) * Entry_6_4_1.psi (a ^ 3) (q ^ 9) := by
  have hq9 : ‖q ^ 9‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs9 := Entry_6_4_1.psiTerm_summable (a ^ 3) (q ^ 9) hq9
  calc
    (∑' n : ℕ, Entry_6_4_1.psiTerm a q (1 + 3 * n)) =
        ∑' n : ℕ,
          (a * q) * Entry_6_4_1.psiTerm (a ^ 3) (q ^ 9) n := by
      apply tsum_congr
      intro n
      exact Entry_6_4_2.psiTerm_residue_one a q n
    _ = (a * q) *
        (∑' n : ℕ, Entry_6_4_1.psiTerm (a ^ 3) (q ^ 9) n) :=
      by simpa [mul_assoc] using (hs9.tsum_mul_left (a * q))
    _ = (a * q) * Entry_6_4_1.psi (a ^ 3) (q ^ 9) := by
      rfl

private theorem printedRight_eq_targetSeries
    (a q : ℂ) (hq : chapterDomain q) :
    (1 / 2 : ℂ) * rightMainSeries a q +
        (1 / 2 : ℂ) *
          (Entry_6_4_1.psi a q -
            3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9)) =
      targetSeries a q := by
  have hmain := rightMainSeries_eq_residue_zero_sub_two a q hq
  have htarget := targetSeries_eq_residue_zero_sub_one a q hq
  have hpsi := psi_eq_residue_sum a q hq
  have hone := residueOneSeries_eq a q hq
  have hthree :
      3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9) =
        3 * (∑' n : ℕ, Entry_6_4_1.psiTerm a q (1 + 3 * n)) := by
    calc
      3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9) =
          3 * ((a * q) * Entry_6_4_1.psi (a ^ 3) (q ^ 9)) := by ring
      _ = 3 * (∑' n : ℕ, Entry_6_4_1.psiTerm a q (1 + 3 * n)) := by
        rw [hone]
  rw [hmain, htarget, hpsi, hthree]
  ring

/-! ### q-difference certificate for the normalized left row -/

private noncomputable def normalizedCertificate
    (x Q : ℂ) (n : ℕ) : ℂ :=
  (1 - x ^ 2 * Q ^ n) * normalizedLeftTerm x Q n

private theorem normalizedDifference_eq_certificate
    (x Q : ℂ)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q)
    (n : ℕ) :
    normalizedLeftTerm x Q n -
        x ^ 3 * Q * normalizedLeftTerm (x * Q) Q n =
      normalizedCertificate x Q n - normalizedCertificate x Q (n + 1) := by
  have hshift := shiftedDenominatorAdmissible x Q hden
  have h1 := one_add_ne_zero_of_admissible x Q hden
  have hd0 := hshift n
  have hprod := hshift (n + 1)
  rw [Upstream.finiteQPoch_succ] at hprod
  have hfactor := right_ne_zero_of_mul hprod
  have hsign : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
    rw [pow_succ]
    ring
  have hxsucc : x ^ (2 * (n + 1)) = x ^ (2 * n) * x ^ 2 := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  have hBpow :
      Q ^ Chapter01.Entry_1_6_1.backwardTriangular (n + 1) =
        Q ^ Chapter01.Entry_1_6_1.backwardTriangular n * Q ^ n := by
    rw [backwardTriangular_succ, pow_add]
  have hQtwo : Q ^ (2 * n) = (Q ^ n) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  have hQsucc : Q ^ (n + 1) = Q ^ n * Q := by
    rw [pow_succ]
  unfold normalizedCertificate normalizedLeftTerm
  rw [finiteQPoch_neg_succ_head x Q n,
    finiteQPoch_neg_succ_head x Q (n + 1)]
  rw [Upstream.finiteQPoch_succ]
  rw [hsign, hxsucc, hBpow, mul_pow, hQtwo, hQsucc]
  have hfactor' : 1 - -(x * Q * Q ^ n) ≠ 0 := by
    convert hfactor using 1 <;> (try rfl)
    ring
  field_simp [h1, hd0, hfactor']
  ring

private theorem normalizedCertificate_summable
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) :
    Summable (normalizedCertificate x Q) := by
  have hterm := normalizedLeftTerm_summable x Q hQ hden
  have hmajor : Summable (fun n : ℕ =>
      (1 + ‖x‖ ^ 2) * ‖normalizedLeftTerm x Q n‖) :=
    hterm.norm.mul_left (1 + ‖x‖ ^ 2)
  apply hmajor.of_norm_bounded
  intro n
  rw [normalizedCertificate, norm_mul]
  have hQpow : ‖Q ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg Q) hQ.le
  calc
    ‖1 - x ^ 2 * Q ^ n‖ * ‖normalizedLeftTerm x Q n‖ ≤
        (1 + ‖x‖ ^ 2 * ‖Q ^ n‖) *
          ‖normalizedLeftTerm x Q n‖ := by
      gcongr
      calc
        ‖1 - x ^ 2 * Q ^ n‖ ≤ ‖1‖ + ‖x ^ 2 * Q ^ n‖ := norm_sub_le 1 (x ^ 2 * Q ^ n)
        _ = 1 + ‖x ^ 2 * Q ^ n‖ := by simp
        _ = 1 + ‖x‖ ^ 2 * ‖Q ^ n‖ := by simp [norm_mul, norm_pow]
    _ ≤ (1 + ‖x‖ ^ 2) * ‖normalizedLeftTerm x Q n‖ := by
      gcongr
      exact mul_le_of_le_one_right (sq_nonneg ‖x‖) hQpow

private theorem tsum_normalizedCertificate_difference
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) :
    (∑' n : ℕ,
      (normalizedCertificate x Q n - normalizedCertificate x Q (n + 1))) =
      normalizedCertificate x Q 0 := by
  have hcert := normalizedCertificate_summable x Q hQ hden
  have hshift : Summable (fun n : ℕ => normalizedCertificate x Q (n + 1)) := by
    simpa [Function.comp_def] using
      hcert.comp_injective Nat.succ_injective
  calc
    (∑' n : ℕ,
        (normalizedCertificate x Q n - normalizedCertificate x Q (n + 1))) =
        (∑' n : ℕ, normalizedCertificate x Q n) -
          ∑' n : ℕ, normalizedCertificate x Q (n + 1) :=
      hcert.tsum_sub hshift
    _ = normalizedCertificate x Q 0 := by
      rw [hcert.tsum_eq_zero_add]
      ring

private theorem normalizedCertificate_zero
    (x Q : ℂ)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) :
    normalizedCertificate x Q 0 = 1 - x := by
  have h1 := one_add_ne_zero_of_admissible x Q hden
  rw [normalizedCertificate, normalizedLeftTerm]
  simp [Chapter01.Entry_1_6_1.backwardTriangular,
    Upstream.finiteQPoch_succ]
  field_simp [h1]
  ring

private theorem normalizedLeftSeries_functional
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) :
    normalizedLeftSeries x Q =
      (1 - x) + x ^ 3 * Q * normalizedLeftSeries (x * Q) Q := by
  have hshiftDen := shiftedDenominatorAdmissible x Q hden
  have ha := normalizedLeftTerm_summable x Q hQ hden
  have hb := normalizedLeftTerm_summable (x * Q) Q hQ hshiftDen
  have hscaled := hb.mul_left (x ^ 3 * Q)
  have hsum :
      normalizedLeftSeries x Q -
          x ^ 3 * Q * normalizedLeftSeries (x * Q) Q =
        normalizedCertificate x Q 0 := by
    calc
      normalizedLeftSeries x Q -
          x ^ 3 * Q * normalizedLeftSeries (x * Q) Q =
        (∑' n : ℕ, normalizedLeftTerm x Q n) -
          ∑' n : ℕ, x ^ 3 * Q * normalizedLeftTerm (x * Q) Q n := by
            rw [normalizedLeftSeries, normalizedLeftSeries, tsum_mul_left]
      _ = ∑' n : ℕ,
          (normalizedLeftTerm x Q n -
            x ^ 3 * Q * normalizedLeftTerm (x * Q) Q n) :=
        (ha.tsum_sub hscaled).symm
      _ = ∑' n : ℕ,
          (normalizedCertificate x Q n - normalizedCertificate x Q (n + 1)) :=
        tsum_congr (normalizedDifference_eq_certificate x Q hden)
      _ = normalizedCertificate x Q 0 :=
        tsum_normalizedCertificate_difference x Q hQ hden
  rw [normalizedCertificate_zero x Q hden] at hsum
  linear_combination hsum

private theorem normalizedTargetTerm_succ
    (x Q : ℂ) (n : ℕ) :
    normalizedTargetTerm x Q (n + 1) =
      x ^ 3 * Q * normalizedTargetTerm (x * Q) Q n := by
  rw [normalizedTargetTerm_eq_factored, normalizedTargetTerm_eq_factored]
  rw [backwardTriangular_succ]
  rw [show 3 * (n + 1) = 3 + 3 * n by omega, pow_add]
  rw [show
      3 * (Chapter01.Entry_1_6_1.backwardTriangular n + n) + (n + 1) =
        1 + 3 * n +
          (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) by omega,
    pow_add, pow_add]
  rw [mul_pow, pow_succ]
  simp only [pow_one]
  ring

private theorem normalizedTargetSeries_functional
    (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    normalizedTargetSeries x Q =
      (1 - x) + x ^ 3 * Q * normalizedTargetSeries (x * Q) Q := by
  have hs := normalizedTargetTerm_summable x Q hQ
  have htailSum :
      (∑' n : ℕ, normalizedTargetTerm x Q (n + 1)) =
        x ^ 3 * Q * normalizedTargetSeries (x * Q) Q := by
    rw [normalizedTargetSeries, ← tsum_mul_left]
    exact tsum_congr (normalizedTargetTerm_succ x Q)
  rw [normalizedTargetSeries, hs.tsum_eq_zero_add, htailSum]
  simp [normalizedTargetTerm,
    Chapter01.Entry_1_6_1.backwardTriangular]

/-! ### Reciprocal-endpoint local producer -/

private theorem endpointAffine_specialization
    (x Q : ℂ) (n : ℕ) :
    Chapter01.Entry_1_6_1.affinePochhammer
        (-(x * Q)) (x ^ 2 * Q) Q n =
      (-(x * Q)) ^ n * Upstream.finiteQPoch (-x) Q n := by
  induction n with
  | zero => simp [Chapter01.Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Chapter01.Entry_1_6_1.affinePochhammer_succ, ih,
        Upstream.finiteQPoch_succ, pow_succ]
      ring

private theorem endpointMonomial_eq (x Q : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * (x ^ 2) ^ n *
        Q ^ Chapter01.Entry_1_6_1.backwardTriangular n *
        (-(x * Q)) ^ n * Q ^ (n * (n - 1)) =
      x ^ (3 * n) *
        Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) := by
  have htwo := two_mul_backwardTriangular n
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hneg :
      (-(x * Q)) ^ n = (-1 : ℂ) ^ n * x ^ n * Q ^ n := by
    rw [neg_pow, mul_pow]
    ring
  have hx : (x ^ 2) ^ n * x ^ n = x ^ (3 * n) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hQpow :
      Q ^ Chapter01.Entry_1_6_1.backwardTriangular n * Q ^ n *
          Q ^ (n * (n - 1)) =
        Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hneg]
  calc
    (-1 : ℂ) ^ n * (x ^ 2) ^ n *
        Q ^ Chapter01.Entry_1_6_1.backwardTriangular n *
        ((-1 : ℂ) ^ n * x ^ n * Q ^ n) * Q ^ (n * (n - 1)) =
      ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
        ((x ^ 2) ^ n * x ^ n) *
        (Q ^ Chapter01.Entry_1_6_1.backwardTriangular n * Q ^ n *
          Q ^ (n * (n - 1))) := by ring
    _ = _ := by rw [hsign, hx, hQpow]; ring

private theorem endpointLeftTerm_eq_scaledNormalized
    (x Q : ℂ)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q)
    (n : ℕ) :
    Chapter01.RogersFineReciprocalEndpoint.leftTerm
        (x ^ 2) (-(x * Q)) Q 0 n =
      (1 + x) * normalizedLeftTerm x Q n := by
  have hshift := shiftedDenominatorAdmissible x Q hden
  have h1 := one_add_ne_zero_of_admissible x Q hden
  rw [Chapter01.RogersFineReciprocalEndpoint.leftTerm,
    Chapter01.Entry_1_6_1.affinePochhammer_zero,
    normalizedLeftTerm, finiteQPoch_neg_succ_head]
  rw [show (x ^ 2) ^ n = x ^ (2 * n) by rw [pow_mul]]
  field_simp [h1, hshift n]

private theorem endpointRightTerm_eq_scaledNormalized
    (x Q : ℂ)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q)
    (n : ℕ) :
    Chapter01.RogersFineReciprocalEndpoint.rightTerm
        (x ^ 2) (-(x * Q)) Q 0 n =
      (1 + x) * normalizedTargetTerm x Q n := by
  have hshift := shiftedDenominatorAdmissible x Q hden
  have hmono := endpointMonomial_eq x Q n
  have hQtwo : Q ^ (2 * n) = (Q ^ n) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  have hfactor :
      1 - x ^ 2 * Q ^ (2 * n) =
        (1 - x * Q ^ n) * (1 + x * Q ^ n) := by
    rw [hQtwo]
    ring
  have hcross :
      Upstream.finiteQPoch (-x) Q n * (1 + x * Q ^ n) =
        (1 + x) * Upstream.finiteQPoch (-(x * Q)) Q n := by
    simpa [mul_comm] using
      (finiteQPoch_neg_shift_cancellation x Q n).symm
  calc
    Chapter01.RogersFineReciprocalEndpoint.rightTerm
        (x ^ 2) (-(x * Q)) Q 0 n =
      ((-1 : ℂ) ^ n * (x ^ 2) ^ n *
          Q ^ Chapter01.Entry_1_6_1.backwardTriangular n *
          (-(x * Q)) ^ n * Q ^ (n * (n - 1))) *
        Upstream.finiteQPoch (-x) Q n *
        (1 - x ^ 2 * Q ^ (2 * n)) *
        (Upstream.finiteQPoch (-(x * Q)) Q n)⁻¹ := by
      rw [Chapter01.RogersFineReciprocalEndpoint.rightTerm,
        Chapter01.Entry_1_6_1.affinePochhammer_zero,
        endpointAffine_specialization]
      simp only [zero_mul]
      rw [show Upstream.finiteQPoch 0 Q n = 1 by
        simp [Upstream.finiteQPoch]]
      simp only [inv_one, mul_one]
      ring
    _ = x ^ (3 * n) *
        Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) *
        Upstream.finiteQPoch (-x) Q n *
        (1 - x ^ 2 * Q ^ (2 * n)) *
        (Upstream.finiteQPoch (-(x * Q)) Q n)⁻¹ := by
      rw [hmono]
    _ = x ^ (3 * n) *
        Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) *
        (1 - x * Q ^ n) *
        (Upstream.finiteQPoch (-x) Q n * (1 + x * Q ^ n)) *
        (Upstream.finiteQPoch (-(x * Q)) Q n)⁻¹ := by
      rw [hfactor]
      ring
    _ = x ^ (3 * n) *
        Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) *
        (1 - x * Q ^ n) *
        ((1 + x) * Upstream.finiteQPoch (-(x * Q)) Q n) *
        (Upstream.finiteQPoch (-(x * Q)) Q n)⁻¹ := by
      rw [hcross]
    _ = x ^ (3 * n) *
        Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) *
        (1 - x * Q ^ n) * (1 + x) *
        (Upstream.finiteQPoch (-(x * Q)) Q n *
          (Upstream.finiteQPoch (-(x * Q)) Q n)⁻¹) := by ring
    _ = (1 + x) *
        (x ^ (3 * n) *
          Q ^ (3 * Chapter01.Entry_1_6_1.backwardTriangular n + n) *
          (1 - x * Q ^ n)) := by
      rw [mul_inv_cancel₀ (hshift n)]
      ring
    _ = (1 + x) * normalizedTargetTerm x Q n := by
      rw [normalizedTargetTerm_eq_factored]

private noncomputable def normalizedStatement (x Q : ℂ) : Prop :=
  normalizedLeftSeries x Q = normalizedTargetSeries x Q

private theorem normalizedLocalIdentity
    (x Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hlocal : ‖x ^ 2‖ < 1)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) :
    normalizedStatement x Q := by
  have hb := shiftedDenominatorAdmissible x Q hden
  have h1 := one_add_ne_zero_of_admissible x Q hden
  have hend := Chapter01.RogersFineReciprocalEndpoint.endpointIdentity
    (x ^ 2) (-(x * Q)) Q hQ hQ0 hlocal hb
  rw [Chapter01.RogersFineReciprocalEndpoint.leftSeries,
    Chapter01.RogersFineReciprocalEndpoint.rightSeries] at hend
  rw [normalizedStatement]
  apply mul_left_cancel₀ h1
  calc
    (1 + x) * normalizedLeftSeries x Q =
        ∑' n : ℕ,
          Chapter01.RogersFineReciprocalEndpoint.leftTerm
            (x ^ 2) (-(x * Q)) Q 0 n := by
      rw [normalizedLeftSeries, ← tsum_mul_left]
      apply tsum_congr
      intro n
      exact (endpointLeftTerm_eq_scaledNormalized x Q hden n).symm
    _ = ∑' n : ℕ,
          Chapter01.RogersFineReciprocalEndpoint.rightTerm
            (x ^ 2) (-(x * Q)) Q 0 n := hend
    _ = (1 + x) * normalizedTargetSeries x Q := by
      rw [normalizedTargetSeries, ← tsum_mul_left]
      apply tsum_congr
      intro n
      exact endpointRightTerm_eq_scaledNormalized x Q hden n

/-! ### Global continuation in `x` -/

private theorem normalized_of_shift
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q)
    (hshift : normalizedStatement (x * Q) Q) :
    normalizedStatement x Q := by
  rw [normalizedStatement] at hshift ⊢
  rw [normalizedLeftSeries_functional x Q hQ hden,
    normalizedTargetSeries_functional x Q hQ, hshift]

private theorem normalized_of_iterate
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q)
    (N : ℕ)
    (hN : normalizedStatement (x * Q ^ N) Q) :
    normalizedStatement x Q := by
  induction N generalizing x with
  | zero => simpa using hN
  | succ N ih =>
      have hdenShift := shiftedDenominatorAdmissible x Q hden
      have hshift : normalizedStatement (x * Q) Q := by
        apply ih (x := x * Q) hdenShift
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hN
      exact normalized_of_shift x Q hQ hden hshift

private theorem exists_normalized_local_shift
    (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∃ N : ℕ, ‖(x * Q ^ N) ^ 2‖ < 1 := by
  have hpow : Tendsto (fun N : ℕ => Q ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have ht : Tendsto (fun N : ℕ => (x * Q ^ N) ^ 2) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hpow).pow 2
  have hnorm := tendsto_norm.comp ht
  have hzero : ‖(0 : ℂ)‖ < 1 := by norm_num
  have hevent : ∀ᶠ N : ℕ in atTop, ‖(x * Q ^ N) ^ 2‖ < 1 :=
    hnorm.eventually (eventually_lt_nhds hzero)
  exact Filter.Eventually.exists hevent

private theorem normalizedIdentity_Q_zero
    (x : ℂ)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) 0) :
    normalizedStatement x 0 := by
  rw [normalizedStatement,
    normalizedLeftSeries_functional x 0 (by norm_num) hden,
    normalizedTargetSeries_functional x 0 (by norm_num)]
  ring

private theorem normalizedIdentity
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) :
    normalizedStatement x Q := by
  by_cases hQ0 : Q = 0
  · subst Q
    exact normalizedIdentity_Q_zero x hden
  · obtain ⟨N, hlocal⟩ := exists_normalized_local_shift x Q hQ
    have hdenN :
        Chapter01.RogersFine.DenominatorAdmissible (-(x * Q ^ N)) Q := by
      simpa only [neg_mul] using
        Chapter01.RogersFine.denominatorAdmissible_shift_pow (-x) Q hden N
    apply normalized_of_iterate x Q hQ hden N
    exact normalizedLocalIdentity (x * Q ^ N) Q hQ hQ0 hlocal hdenN

/-! ### Capstone -/

/-- The literal Entry 6.4.3 identity on the ordinary-quotient regular locus. -/
theorem entry
    (a q : ℂ) (hq : chapterDomain q)
    (hreg : LiteralAdmissible a q) :
    literalStatement a q := by
  have hQ := norm_q_cube_lt_one q hq
  have hden := literalDenominatorAdmissible a q hreg
  have hnorm := normalizedIdentity (a * q) (q ^ 3) hQ hden
  rw [literalStatement]
  calc
    literalLeftSeries a q = normalizedLeftSeries (a * q) (q ^ 3) :=
      literalLeftSeries_eq_normalized a q
    _ = normalizedTargetSeries (a * q) (q ^ 3) := hnorm
    _ = targetSeries a q := (targetSeries_eq_normalized a q).symm
    _ = (1 / 2 : ℂ) * rightMainSeries a q +
        (1 / 2 : ℂ) *
          (Entry_6_4_1.psi a q -
            3 * a * q * Entry_6_4_1.psi (a ^ 3) (q ^ 9)) :=
      (printedRight_eq_targetSeries a q hq).symm

/-- Catalog-facing name requested for the proved regular-locus entry. -/
theorem entryTheorem
    (a q : ℂ) (hq : chapterDomain q)
    (hreg : LiteralAdmissible a q) :
    literalStatement a q :=
  entry a q hq hreg

/-! ## Product-tail continuation across all denominator zeros

Multiplying by `(-x;Q)_infinity` changes each normalized quotient summand
into a complementary product tail. A polynomial telescoping certificate
proves a q-difference recurrence even where the clearing product vanishes.
The existing regular identity provides a seed after sufficiently many
q-shifts; backward iteration uses no cancellation.
-/

/-- Normalized coefficient times the complementary tail after `n+1` factors.
Every exponent is nonnegative; the definition therefore also covers `Q=0`. -/
private noncomputable def continuedNormalizedTerm (x Q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ)^n*x^(2*n)*Q^Chapter01.Entry_1_6_1.backwardTriangular n *
    Entry_6_3_1_Coefficients.shiftedTail x Q n

/-- The normalized pole-safe sum is used for backward q-shift continuation. -/
private noncomputable def continuedNormalizedSeries (x Q : ℂ) : ℂ :=
  ∑' n, continuedNormalizedTerm x Q n

/-- A uniform bound on the complementary product tails and the quadratic
q-exponent dominate the shifted summands by a summable theta majorant. -/
private theorem continuedNormalizedTerm_summable (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (continuedNormalizedTerm x Q) := by
  obtain ⟨C, hC0, hC⟩ :=
    Entry_6_3_1_Coefficients.exists_shiftedTail_norm_bound x Q hQ
  have hbase := Chapter01.EntirePochSeries.summable_pow_mul_triangular
    (‖x‖ ^ 2) Q (pow_nonneg (norm_nonneg x) 2) hQ
  have hmajor : Summable (fun n : ℕ =>
      (C * ‖x‖ ^ 2) *
        ((‖x‖ ^ 2) ^ n *
          ‖Q ^ RNotesQseries.triangular n‖)) :=
    hbase.mul_left (C * ‖x‖ ^ 2)
  have htail : Summable (fun n : ℕ => continuedNormalizedTerm x Q (n + 1)) := by
    apply hmajor.of_norm_bounded
    intro n
    have hB :
        Chapter01.Entry_1_6_1.backwardTriangular (n + 1) =
          RNotesQseries.triangular n := by
      rw [backwardTriangular_succ,
        Chapter01.Entry_1_6_1.backwardTriangular_add]
    have hxpow :
        ‖x‖ ^ (2 * (n + 1)) =
          ‖x‖ ^ 2 * (‖x‖ ^ 2) ^ n := by
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, pow_mul]
    simp only [continuedNormalizedTerm, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow]
    rw [hB, hxpow]
    have hpoch : ‖Entry_6_3_1_Coefficients.shiftedTail x Q (n+1)‖ ≤ C :=
      hC (n+1)
    calc
      _ =
          (‖x‖ ^ 2 * (‖x‖ ^ 2) ^ n *
              ‖Q‖ ^ RNotesQseries.triangular n) *
            ‖Entry_6_3_1_Coefficients.shiftedTail x Q (n+1)‖ :=
        by ring
      _ ≤
          (‖x‖ ^ 2 * (‖x‖ ^ 2) ^ n *
              ‖Q‖ ^ RNotesQseries.triangular n) * C :=
        by
          exact mul_le_mul_of_nonneg_left hpoch (by positivity)
      _ =
          ‖x‖ ^ 2 * (‖x‖ ^ 2) ^ n *
            ‖Q‖ ^ RNotesQseries.triangular n * C :=
        by ring
      _ =
          (C * ‖x‖ ^ 2) *
            ((‖x‖ ^ 2) ^ n *
              ‖Q‖ ^ RNotesQseries.triangular n) :=
        by ring
  exact (summable_nat_add_iff 1).1 htail

/-- The finite product decomposition identifies the cleared normalized
quotient with its tail summand on the regular locus. -/
private theorem continuedNormalizedTerm_eq_cleared (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) (n : ℕ) :
    continuedNormalizedTerm x Q n =
      qPochhammerInfinity (-x) Q * normalizedLeftTerm x Q n := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift (-x) Q hQ (n+1)
  have hp : (-x)*Q^(n+1) = (-x*Q)*Q^n := by rw [pow_succ]; ring
  rw [hsplit, hp]
  unfold continuedNormalizedTerm normalizedLeftTerm Entry_6_3_1_Coefficients.shiftedTail
  field_simp [hden (n+1)]
  rw [mul_div_cancel_right₀ _ (hden (n+1))]

/-- Summing the exact finite-product split identifies the tail sum with
the cleared quotient wherever all finite prefixes are nonzero. -/
private theorem continuedNormalizedSeries_eq_cleared (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hden : Chapter01.RogersFine.DenominatorAdmissible (-x) Q) :
    continuedNormalizedSeries x Q = qPochhammerInfinity (-x) Q * normalizedLeftSeries x Q := by
  unfold continuedNormalizedSeries normalizedLeftSeries
  rw [← tsum_mul_left]
  exact tsum_congr (continuedNormalizedTerm_eq_cleared x Q hQ hden)

/-- The certificate is the same polynomial numerator as on the regular locus,
but its product-tail form remains meaningful at every pole. -/
private noncomputable def continuedCertificate (x Q : ℂ) (n : ℕ) : ℂ :=
  (1-x^2*Q^n)*continuedNormalizedTerm x Q n

/-- Extracting one factor from the complementary tail turns the difference
between successive parameter shifts into an exact polynomial telescope. -/
private theorem continuedDifference_eq_certificate (x Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    continuedNormalizedTerm x Q n - x^3*Q*(1+x)*continuedNormalizedTerm (x*Q) Q n =
      continuedCertificate x Q n - continuedCertificate x Q (n+1) := by
  have ht := Entry_6_3_1_Coefficients.shiftedTail_eq_factor_mul_succ x Q hQ n
  have hshift : Entry_6_3_1_Coefficients.shiftedTail (x*Q) Q n =
      Entry_6_3_1_Coefficients.shiftedTail x Q (n+1) := by
    unfold Entry_6_3_1_Coefficients.shiftedTail
    congr 1
    rw [pow_succ]
    ring
  unfold continuedCertificate continuedNormalizedTerm
  rw [hshift, ht, backwardTriangular_succ]
  simp only [pow_add, mul_pow, pow_succ]
  ring

private theorem continuedCertificate_summable
    (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (continuedCertificate x Q) := by
  have hterm := continuedNormalizedTerm_summable x Q hQ
  have hmajor : Summable (fun n : ℕ =>
      (1 + ‖x‖ ^ 2) * ‖continuedNormalizedTerm x Q n‖) :=
    hterm.norm.mul_left (1 + ‖x‖ ^ 2)
  apply hmajor.of_norm_bounded
  intro n
  rw [continuedCertificate, norm_mul]
  have hQpow : ‖Q ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg Q) hQ.le
  calc
    ‖1 - x ^ 2 * Q ^ n‖ * ‖continuedNormalizedTerm x Q n‖ ≤
        (1 + ‖x‖ ^ 2 * ‖Q ^ n‖) *
          ‖continuedNormalizedTerm x Q n‖ := by
      gcongr
      calc
        ‖1 - x ^ 2 * Q ^ n‖ ≤ ‖1‖ + ‖x ^ 2 * Q ^ n‖ := norm_sub_le 1 (x ^ 2 * Q ^ n)
        _ = 1 + ‖x ^ 2 * Q ^ n‖ := by simp
        _ = 1 + ‖x‖ ^ 2 * ‖Q ^ n‖ := by simp [norm_pow]
    _ ≤ (1 + ‖x‖ ^ 2) * ‖continuedNormalizedTerm x Q n‖ := by
      gcongr
      exact mul_le_of_le_one_right (sq_nonneg ‖x‖) hQpow

private theorem tsum_continuedCertificate_difference
    (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    (∑' n : ℕ,
      (continuedCertificate x Q n - continuedCertificate x Q (n + 1))) =
      continuedCertificate x Q 0 := by
  have hcert := continuedCertificate_summable x Q hQ
  have hshift : Summable (fun n : ℕ => continuedCertificate x Q (n + 1)) := by
    simpa [Function.comp_def] using
      hcert.comp_injective Nat.succ_injective
  calc
    (∑' n : ℕ,
        (continuedCertificate x Q n - continuedCertificate x Q (n + 1))) =
        (∑' n : ℕ, continuedCertificate x Q n) -
          ∑' n : ℕ, continuedCertificate x Q (n + 1) :=
      hcert.tsum_sub hshift
    _ = continuedCertificate x Q 0 := by
      rw [hcert.tsum_eq_zero_add]
      ring

/-- Extract the first factor of the infinite product without cancellation;
the equality remains valid at `x=-1`. -/
private theorem clearingProduct_shift (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    qPochhammerInfinity (-x) Q = (1+x)*qPochhammerInfinity (-(x*Q)) Q := by
  have h := qPochhammerInfinity_eq_finite_mul_shift (-x) Q hQ 1
  simpa [Upstream.finiteQPoch, RNotesQseries.qPoch] using h

/-- At index zero the certificate is `(1-x²)` times the shifted product;
restoring its first factor gives `(1-x)(-x;Q)_infinity`. -/
private theorem continuedCertificate_zero (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    continuedCertificate x Q 0 = (1-x)*qPochhammerInfinity (-x) Q := by
  rw [clearingProduct_shift x Q hQ]
  simp [continuedCertificate, continuedNormalizedTerm,
    Entry_6_3_1_Coefficients.shiftedTail, Chapter01.Entry_1_6_1.backwardTriangular]
  ring

/-- Summing the polynomial certificate yields the cleared q-difference
equation on the whole parameter plane, including every product zero. -/
private theorem continuedNormalizedSeries_functional (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    continuedNormalizedSeries x Q = (1-x)*qPochhammerInfinity (-x) Q +
      x^3*Q*(1+x)*continuedNormalizedSeries (x*Q) Q := by
  have hf := continuedNormalizedTerm_summable x Q hQ
  have hg := (continuedNormalizedTerm_summable (x*Q) Q hQ).mul_left (x^3*Q*(1+x))
  have hsum := tsum_continuedCertificate_difference x Q hQ
  have heq : (∑' n : ℕ, (continuedCertificate x Q n - continuedCertificate x Q (n+1))) =
      continuedNormalizedSeries x Q - x^3*Q*(1+x)*continuedNormalizedSeries (x*Q) Q := by
    simp_rw [← continuedDifference_eq_certificate x Q hQ]
    rw [hf.tsum_sub hg, tsum_mul_left]
    rfl
  rw [heq, continuedCertificate_zero x Q hQ] at hsum
  linear_combination hsum

/-- Backward q-shifting propagates the cleared identity without dividing by
`1+x` or by any infinite product, so exceptional parameters are retained. -/
private theorem continuedNormalized_of_shift (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (h : continuedNormalizedSeries (x*Q) Q =
      qPochhammerInfinity (-(x*Q)) Q * normalizedTargetSeries (x*Q) Q) :
    continuedNormalizedSeries x Q = qPochhammerInfinity (-x) Q * normalizedTargetSeries x Q := by
  rw [continuedNormalizedSeries_functional x Q hQ, h,
    normalizedTargetSeries_functional x Q hQ, clearingProduct_shift x Q hQ]
  ring

/-- Shift the parameter until its norm is less than one, where every finite
prefix is nonzero and the proved regular identity supplies the seed. A finite
backward iteration of the cleared recurrence retains all exceptional points. -/
private theorem continuedNormalizedIdentity (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    continuedNormalizedSeries x Q = qPochhammerInfinity (-x) Q * normalizedTargetSeries x Q := by
  have hpow : Tendsto (fun n : ℕ => x*Q^n) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ)
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ‖x*Q^N‖ < 1 :=
    (hpow.norm.eventually (eventually_lt_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))).exists
  have hden : Chapter01.RogersFine.DenominatorAdmissible (-(x*Q^N)) Q := by
    intro n
    exact finiteQPoch_ne_zero_of_norm_lt_one _ _ (by simpa using hN) hQ n
  have hseed : continuedNormalizedSeries (x*Q^N) Q =
      qPochhammerInfinity (-(x*Q^N)) Q * normalizedTargetSeries (x*Q^N) Q := by
    rw [continuedNormalizedSeries_eq_cleared _ _ hQ hden]
    exact congrArg (qPochhammerInfinity (-(x*Q^N)) Q * ·)
      (normalizedIdentity _ _ hQ hden)
  clear hden hN hpow
  induction N generalizing x with
  | zero => simpa using hseed
  | succ N ih =>
    apply continuedNormalized_of_shift x Q hQ
    apply ih (x := x*Q)
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hseed

/-! ## Source-facing continuation and exact quotient bridge -/

/-- The infinite product that clears every printed finite denominator. -/
noncomputable def clearingProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a*q) (q^3)

/-- The complementary tail after the first `n+1` printed denominator factors. -/
noncomputable def continuationTail (a q : ℂ) (n : ℕ) : ℂ :=
  Entry_6_3_1_Coefficients.shiftedTail (a*q) (q^3) n

/-- Replacing the finite denominator by its complementary infinite product
retains the printed numerator and gives a pole-safe summand. -/
noncomputable def continuedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ)^n*a^(2*n)*q^(n*(3*n+1)/2)*continuationTail a q n

/-- The absolutely convergent product-tail continuation of the left row. -/
noncomputable def continuedLeftSeries (a q : ℂ) : ℂ :=
  ∑' n, continuedLeftTerm a q n

/-- The correction changes only the quotient interpretation; the right side
is exactly the combination of partial-theta series printed in Entry 6.4.3. -/
noncomputable def correctedRightSeries (a q : ℂ) : ℂ :=
  (1/2 : ℂ)*rightMainSeries a q +
    (1/2 : ℂ)*(Entry_6_4_1.psi a q - 3*a*q*Entry_6_4_1.psi (a^3) (q^9))

/-- The substitution `x=a*q`, `Q=q³` converts the printed exponent
into the normalized backward-triangular exponent without dividing by `q`. -/
private theorem continuedLeftTerm_eq_normalized (a q : ℂ) (n : ℕ) :
    continuedLeftTerm a q n = continuedNormalizedTerm (a*q) (q^3) n := by
  unfold continuedLeftTerm continuationTail continuedNormalizedTerm
  rw [literalExponent_eq_normalized, pow_add, mul_pow]
  rw [show (q^3)^Chapter01.Entry_1_6_1.backwardTriangular n =
      q^(3*Chapter01.Entry_1_6_1.backwardTriangular n) by rw [← pow_mul]]
  ring

/-- Absolute convergence of the corrected row holds on the entire source
disk, with no restriction on the parameter `a` or on the clearing product. -/
theorem continuedLeftTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (continuedLeftTerm a q) := by
  apply (continuedNormalizedTerm_summable (a*q) (q^3)
    (norm_q_cube_lt_one q hq)).congr
  intro n
  exact (continuedLeftTerm_eq_normalized a q n).symm

/-- Entry 6.4.3 after clearing the omitted finite-product poles. The same
q-difference certificate holds at the poles, so this identity covers every
complex `a` on the source disk, including zeros of `(-a*q;q³)_infinity`. -/
theorem correctedIdentity (a q : ℂ) (hq : chapterDomain q) :
    continuedLeftSeries a q = clearingProduct a q * correctedRightSeries a q := by
  have htarget := printedRight_eq_targetSeries a q hq
  rw [targetSeries_eq_normalized] at htarget
  change correctedRightSeries a q = normalizedTargetSeries (a*q) (q^3) at htarget
  unfold continuedLeftSeries
  simp_rw [continuedLeftTerm_eq_normalized]
  change continuedNormalizedSeries (a*q) (q^3) = _
  rw [continuedNormalizedIdentity _ _ (norm_q_cube_lt_one q hq), ← htarget]
  simp only [clearingProduct, neg_mul]

/-- Exact relation to the printed ordinary quotient: multiplication by the
clearing product replaces each denominator by its complementary tail. The
regularity premise is used only in this quotient-to-tail bridge. -/
theorem relationToSource (a q : ℂ) (hq : chapterDomain q)
    (hreg : LiteralAdmissible a q) :
    clearingProduct a q * literalLeftSeries a q = continuedLeftSeries a q := by
  rw [literalLeftSeries_eq_normalized]
  unfold continuedLeftSeries
  simp_rw [continuedLeftTerm_eq_normalized]
  change clearingProduct a q * normalizedLeftSeries (a*q) (q^3) =
    continuedNormalizedSeries (a*q) (q^3)
  rw [continuedNormalizedSeries_eq_cleared _ _ (norm_q_cube_lt_one q hq)
    (literalDenominatorAdmissible a q hreg)]
  simp only [clearingProduct, neg_mul]

end

end RNotes.PartII.Chapter06.Entry_6_4_3


