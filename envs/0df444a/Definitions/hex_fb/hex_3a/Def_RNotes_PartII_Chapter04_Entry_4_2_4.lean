-- Prove2me | Definitions.hex_fb.hex_3a.Def_RNotes_PartII_Chapter04_Entry_4_2_4
-- name    : RNotes_PartII_Chapter04_Entry_4_2_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:11:26.622748+00:00
-- url     : https://prove2.me/theorems/fb3a5f47-5c8d-5ce6-9eeb-ee79cfda1675
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_4
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 41 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_4 of the rnote repository at ff7e780a.

import Definitions.hex_5e.hex_e5.Def_RNotes_PartII_Chapter04_Entry_4_2_3_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.2.4

The source obtains this identity from Entry 4.2.3 by replacing `a` with
`-a` and setting `c=0`.  The homogeneous numerator retains the intended
value at `b=0`; the remaining `(-b*q;q)_n` denominators require an explicit
admissibility condition.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_4

open RNotes

noncomputable section

namespace Entry423

abbrev chapterDomain := Entry_4_2_3.chapterDomain
abbrev DenominatorAdmissible := Entry_4_2_3.DenominatorAdmissible
abbrev homogeneousPoch := Entry_4_2_3.homogeneousPoch

end Entry423

/-- The parameter range printed by the source before reciprocal and
denominator regularity are taken into account. -/
def printedDomain (_a _b q : ℂ) : Prop := Entry423.chapterDomain q

/-- The locus where the printed reciprocal parameter and denominators have
their ordinary meanings. -/
def literalDomain (b q : ℂ) : Prop :=
  b ≠ 0 ∧ Entry423.DenominatorAdmissible b q

/-- The homogeneous continuation of `(a*q/b;q)_n*b^n`. -/
noncomputable def homogeneousPoch (a b q : ℂ) (n : ℕ) : ℂ :=
  Entry423.homogeneousPoch (-(a * q)) b q n

theorem literalPoch_mul_pow_eq_homogeneousPoch
    (a b q : ℂ) (hb : b ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (a * q / b) q n * b ^ n =
      homogeneousPoch a b q n := by
  simpa [homogeneousPoch] using
    Entry_4_2_3.literalPoch_mul_pow_eq_homogeneousPoch
      (-(a * q)) b q hb n

theorem homogeneousPoch_zero (a q : ℂ) (n : ℕ) :
    homogeneousPoch a 0 q n =
      (-1 : ℂ) ^ n * a ^ n *
        q ^ RNotesQseries.triangular n := by
  calc
    homogeneousPoch a 0 q n =
        (-(a * q)) ^ n * q ^ Nat.choose n 2 :=
      Entry_4_2_3.homogeneousPoch_zero (-(a * q)) q n
    _ = _ := by
      rw [show -(a * q) = (-1 : ℂ) * a * q by ring,
        mul_pow, mul_pow]
      unfold RNotesQseries.triangular
      rw [RNotes.forward_triangular_eq_choose_add, pow_add]
      ring

/-- Ramanujan's exponent `2*n^2+n`. -/
def sourceExponent (n : ℕ) : ℕ := 2 * n ^ 2 + n

theorem triangular_add_entry423Exponent (n : ℕ) :
    RNotesQseries.triangular n +
        Entry_4_2_3.sourceExponent n = sourceExponent n := by
  have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  unfold sourceExponent Entry_4_2_3.sourceExponent
    RNotesQseries.triangular
  rw [RNotes.forward_triangular_eq_choose_add]
  omega

noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  homogeneousPoch a b q n * q ^ RNotesQseries.triangular n /
    Upstream.finiteQPoch q q n

noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

noncomputable def prefactor (a b q : ℂ) : ℂ :=
  qPochhammerInfinity (-(a * q)) q /
    qPochhammerInfinity (-b * q) q

noncomputable def rightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  homogeneousPoch a b q n *
      Upstream.finiteQPoch (-(a * q)) q n *
      (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ sourceExponent n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (-b * q) q n)

noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b q n

/-- The source identity with the reciprocal numerator replaced by its
homogeneous polynomial continuation. -/
noncomputable def statement (a b q : ℂ) : Prop :=
  prefactor a b q * leftSeries a b q = rightSeries a b q

theorem leftTerm_eq_entry423 (a b q : ℂ) (n : ℕ) :
    leftTerm a b q n =
      Entry_4_2_3.leftTerm (-(a * q)) b 0 q n := by
  simp [leftTerm, homogeneousPoch, Entry_4_2_3.leftTerm]

theorem rightTerm_eq_entry423 (a b q : ℂ) (n : ℕ) :
    rightTerm a b q n =
      Entry_4_2_3.rightTerm (-(a * q)) b 0 q n := by
  have hfactor :
      1 - (-(a * q)) * q ^ (2 * n) =
        1 + a * q ^ (2 * n + 1) := by
    rw [pow_succ']
    ring
  have hqpow :
      q ^ RNotesQseries.triangular n *
          q ^ Entry_4_2_3.sourceExponent n =
        q ^ sourceExponent n := by
    rw [← pow_add, triangular_add_entry423Exponent]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hhom :
      Entry_4_2_3.homogeneousPoch (-(a * q)) b q n =
        homogeneousPoch a b q n := rfl
  have hzero :
      Entry_4_2_3.homogeneousPoch (-(a * q)) 0 q n =
        (-1 : ℂ) ^ n * a ^ n *
          q ^ RNotesQseries.triangular n := by
    exact homogeneousPoch_zero a q n
  unfold rightTerm Entry_4_2_3.rightTerm
  rw [hhom, hzero, hfactor]
  simp only [neg_zero, zero_mul,
    Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter, mul_one]
  rw [show (-1 : ℂ) ^ n *
          Upstream.finiteQPoch (-(a * q)) q n *
          homogeneousPoch a b q n *
          ((-1 : ℂ) ^ n * a ^ n *
            q ^ RNotesQseries.triangular n) *
          (1 + a * q ^ (2 * n + 1)) *
          q ^ Entry_4_2_3.sourceExponent n =
        (homogeneousPoch a b q n *
          Upstream.finiteQPoch (-(a * q)) q n *
          (1 + a * q ^ (2 * n + 1)) * a ^ n) *
          ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (q ^ RNotesQseries.triangular n *
            q ^ Entry_4_2_3.sourceExponent n) by ring,
    hsign, hqpow]
  ring

theorem leftSeries_eq_entry423 (a b q : ℂ) :
    leftSeries a b q = Entry_4_2_3.leftSeries (-(a * q)) b 0 q := by
  exact tsum_congr (leftTerm_eq_entry423 a b q)

theorem rightSeries_eq_entry423 (a b q : ℂ) :
    rightSeries a b q = Entry_4_2_3.rightSeries (-(a * q)) b 0 q := by
  exact tsum_congr (rightTerm_eq_entry423 a b q)

theorem prefactor_eq_entry423 (a b q : ℂ) :
    prefactor a b q = Entry_4_2_3.prefactor (-(a * q)) b q := by
  rfl

theorem statement_iff_entry423 (a b q : ℂ) :
    statement a b q ↔ Entry_4_2_3.sourceStatement (-a) b 0 q := by
  rw [statement, Entry_4_2_3.sourceStatement, Entry_4_2_3.statement,
    prefactor_eq_entry423, leftSeries_eq_entry423,
    rightSeries_eq_entry423]
  ring_nf

theorem denominatorAdmissible_zero (q : ℂ) :
    Entry423.DenominatorAdmissible 0 q := by
  intro n
  simp

/-- The left summand in the source's literal reciprocal notation. -/
noncomputable def literalLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q / b) q n * b ^ n *
      q ^ RNotesQseries.triangular n /
    Upstream.finiteQPoch q q n

/-- The right summand in the source's literal reciprocal notation. -/
noncomputable def literalRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q / b) q n *
      Upstream.finiteQPoch (-(a * q)) q n *
      (1 + a * q ^ (2 * n + 1)) * a ^ n * b ^ n *
      q ^ sourceExponent n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (-b * q) q n)

noncomputable def literalLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a b q n

noncomputable def literalRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b q n

/-- The source display read with ordinary reciprocal notation. -/
noncomputable def literalStatement (a b q : ℂ) : Prop :=
  prefactor a b q * literalLeftSeries a b q =
    literalRightSeries a b q

theorem literalLeftTerm_eq_leftTerm (a b q : ℂ)
    (hb : b ≠ 0) (n : ℕ) :
    literalLeftTerm a b q n = leftTerm a b q n := by
  unfold literalLeftTerm leftTerm
  rw [literalPoch_mul_pow_eq_homogeneousPoch a b q hb n]

theorem literalRightTerm_eq_rightTerm (a b q : ℂ)
    (hb : b ≠ 0) (n : ℕ) :
    literalRightTerm a b q n = rightTerm a b q n := by
  unfold literalRightTerm rightTerm
  rw [← literalPoch_mul_pow_eq_homogeneousPoch a b q hb n]
  ring

theorem literalLeftSeries_eq_leftSeries (a b q : ℂ) (hb : b ≠ 0) :
    literalLeftSeries a b q = leftSeries a b q := by
  exact tsum_congr (literalLeftTerm_eq_leftTerm a b q hb)

theorem literalRightSeries_eq_rightSeries (a b q : ℂ) (hb : b ≠ 0) :
    literalRightSeries a b q = rightSeries a b q := by
  exact tsum_congr (literalRightTerm_eq_rightTerm a b q hb)

theorem statement_iff_literalStatement (a b q : ℂ) (hb : b ≠ 0) :
    statement a b q ↔ literalStatement a b q := by
  rw [statement, literalStatement,
    literalLeftSeries_eq_leftSeries a b q hb,
    literalRightSeries_eq_rightSeries a b q hb]

theorem literalLeftTerm_one_zero (a q : ℂ) :
    literalLeftTerm a 0 q 1 = 0 := by
  simp [literalLeftTerm]

theorem leftTerm_one_zero (a q : ℂ) :
    leftTerm a 0 q 1 = -(a * q ^ 2) / (1 - q) := by
  simp [leftTerm, homogeneousPoch,
    Entry_4_2_3.homogeneousPoch,
    Chapter01.Entry_1_3_2.scaledFinitePoch,
    RNotesQseries.triangular]
  ring

theorem literal_zero_differs_from_homogeneous_continuation :
    printedDomain 1 0 (1 / 2 : ℂ) ∧
      literalLeftTerm 1 0 (1 / 2 : ℂ) 1 ≠
        leftTerm 1 0 (1 / 2 : ℂ) 1 := by
  constructor
  · norm_num [printedDomain, Entry423.chapterDomain,
      Entry_4_2_3.chapterDomain, Complex.norm_real]
  · rw [literalLeftTerm_one_zero, leftTerm_one_zero]
    norm_num

theorem printedDomain_allows_reciprocal_zero :
    ∃ a b q : ℂ, printedDomain a b q ∧ ¬literalDomain b q := by
  refine ⟨0, 0, 0, ?_, ?_⟩
  · norm_num [printedDomain, Entry423.chapterDomain,
      Entry_4_2_3.chapterDomain]
  · simp [literalDomain]

theorem printedDomain_not_denominatorAdmissible :
    ∃ a b q : ℂ,
      printedDomain a b q ∧ b ≠ 0 ∧
        ¬Entry423.DenominatorAdmissible b q := by
  refine ⟨0, -2, (1 / 2 : ℂ), ?_, by norm_num, ?_⟩
  · norm_num [printedDomain, Entry423.chapterDomain,
      Entry_4_2_3.chapterDomain, Complex.norm_real]
  · intro hden
    have hbad := hden 1
    norm_num [Entry423.DenominatorAdmissible,
      Entry_4_2_3.DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible,
      RNotes.Upstream.finiteQPoch] at hbad

theorem printedDomain_failures :
    (∃ a b q : ℂ, printedDomain a b q ∧ ¬literalDomain b q) ∧
      (∃ a b q : ℂ,
        printedDomain a b q ∧ b ≠ 0 ∧
          ¬Entry423.DenominatorAdmissible b q) := by
  exact ⟨printedDomain_allows_reciprocal_zero,
    printedDomain_not_denominatorAdmissible⟩

/-- Entry 4.2.4 on the homogeneous continuation of its printed parameter
range, with the genuine denominator poles excluded. -/
theorem identity (a b q : ℂ) (hq : Entry423.chapterDomain q)
    (hb : Entry423.DenominatorAdmissible b q) :
    statement a b q := by
  rw [statement_iff_entry423]
  exact Entry_4_2_3.identity (-a) b 0 q hq hb
    (denominatorAdmissible_zero q)

theorem literalIdentity (a b q : ℂ) (hq : Entry423.chapterDomain q)
    (hb : Entry423.DenominatorAdmissible b q) (hb0 : b ≠ 0) :
    literalStatement a b q := by
  exact (statement_iff_literalStatement a b q hb0).mp
    (identity a b q hq hb)

end

end RNotes.PartII.Chapter04.Entry_4_2_4


