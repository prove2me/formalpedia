-- Prove2me | Definitions.hex_09.hex_57.Def_RNotes_PartII_Chapter04_Entry_4_3_6
-- name    : RNotes_PartII_Chapter04_Entry_4_3_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:22:27.116312+00:00
-- url     : https://prove2.me/theorems/0957a975-af04-5986-8ea9-9265f94cd4e5
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_6
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_6 of the rnote repository at ff7e780a.

import Definitions.hex_c8.hex_59.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Continuity
import Definitions.hex_17.hex_46.Def_RNotes_PartII_Chapter02_Entry_2_3_1

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.6

Source ID: `AB-LN-P2-C04-ENTRY-04.03.06-P01`.

Source locators: notebook page 28; the displayed identity is on
Andrews--Berndt printed page 90 / one-based full-volume PDF page 98, while
the following proof continues on printed page 91 / PDF page 99.  Source kind:
a printed q-series identity for arbitrary complex `a`, with `n = 0, 1, 2, ...`,
together with its source derivation by setting `b = a^2` in Entry 4.3.5.
Chapter 4 supplies the ambient condition `‖q‖ < 1`.

The source obtains this identity by setting `b=a^2` in Entry 4.3.5.  We
retain that source dependency explicitly.  The printed ordinary quotients
require nonvanishing finite negative prefixes; the denominator-cleared
specialization is valid for every complex `a` on the Chapter 4 disk.

Status: the printed arbitrary-parameter sentence omits those nonvanishing
conditions, so its unrestricted ordinary-quotient reading is `SOURCE-FALSE`
in Lean's totalized-division semantics.  The explicit `literalDomain` below
records the existing sufficient ordinary specialization locus; the cleared
specialization records the correction without weakening the source display.
There is no ambiguity in the displayed formula, and this file preserves the
existing proofs and interfaces without adding a proof attribute.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_6

open RNotes
open scoped BigOperators

noncomputable section

open RNotes.PartII.Chapter04.Entry_4_3_5

/-- The ambient Chapter 4 disk inherited by the entry. -/
def sourceDomain (_a q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The left summand exactly as printed in Entry 4.3.6. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) /
    Upstream.finiteQPoch (-a * q) q (2 * n + 1)

/-- The right summand exactly as printed in Entry 4.3.6. -/
noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q n * (1 - a * q ^ (2 * n + 1)) *
      a ^ (3 * n) * q ^ (n * (5 * n + 3) / 2) /
    Upstream.finiteQPoch (-a * q) q n

noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

/-- Entry 4.3.6 in its literal ordinary-quotient presentation. -/
noncomputable def statement (a q : ℂ) : Prop :=
  leftSeries a q = rightSeries a q

/-- A source pole occurs when one of the displayed negative prefixes
vanishes. -/
def denominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, Upstream.finiteQPoch (-a * q) q n ≠ 0

/-- The ordinary locus used for the direct specialization of Entry 4.3.5.
The extra infinite-product premise is a sufficient specialization locus; the
public corrected theorem below does not retain it. -/
def literalDomain (a q : ℂ) : Prop :=
  sourceDomain a q ∧ a ≠ 0 ∧ denominatorAdmissible a q ∧
    aInfinity a q ≠ 0

/-- The source's unrestricted parameter sentence admits a genuine pole. -/
theorem source_pole :
    sourceDomain (-2) (1 / 2) ∧
      Upstream.finiteQPoch (-(-2 : ℂ) * (1 / 2 : ℂ))
        (1 / 2 : ℂ) 1 = 0 := by
  exact ⟨by norm_num [sourceDomain, Complex.norm_real], source_left_pole⟩

/-- The denominator-cleared meaning is exactly the all-parameter
`b=a^2` specialization of Entry 4.3.5. -/
noncomputable def clearedStatement (a q : ℂ) : Prop :=
  RNotes.PartII.Chapter04.Entry_4_3_5.clearedStatement a (a ^ 2) q

/-- Denominator-cleared Entry 4.3.6 on the full Chapter 4 disk. -/
theorem correctedIdentity (a q : ℂ) (hq : sourceDomain a q) :
    clearedStatement a q := by
  exact RNotes.PartII.Chapter04.Entry_4_3_5.entry435_cleared_identity
    a (a ^ 2) q hq

private theorem sq_ne_zero (a : ℂ) (ha : a ≠ 0) : a ^ 2 ≠ 0 :=
  pow_ne_zero _ ha

private theorem bPrefix_of_aInfinity
    (a q : ℂ) (hq : ‖q‖ < 1) (hinf : aInfinity a q ≠ 0) :
    bPrefixAdmissible (a ^ 2) q := by
  intro n
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a ^ 2 * q ^ 2) (q ^ 2) hq2 n
  intro hzero
  apply hinf
  unfold aInfinity
  rw [hsplit, hzero, zero_mul]

/-- At `b=a^2`, the left summand of Entry 4.3.5 simplifies to the displayed
left summand of Entry 4.3.6. -/
theorem leftTerm_specialization
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.PartII.Chapter04.Entry_4_3_5.leftTerm a (a ^ 2) q n =
      leftTerm a q n := by
  have heuler := euler_sq_prefix_ne_zero q
    (a := a) (b := a ^ 2) hq n
  unfold RNotes.PartII.Chapter04.Entry_4_3_5.leftTerm leftTerm
  have hdiv : a ^ 2 * q ^ 2 / a ^ 2 = q ^ 2 := by
    field_simp [sq_ne_zero a ha]
  rw [hdiv, pow_mul]
  rw [← pow_mul]
  field_simp [heuler]

/-- At `b=a^2`, the inner right summand of Entry 4.3.5 simplifies to the
displayed right summand of Entry 4.3.6. -/
theorem rightTerm_specialization
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1)
    (hden : denominatorAdmissible a q)
    (hb : bPrefixAdmissible (a ^ 2) q) (n : ℕ) :
    rightInnerTerm a (a ^ 2) q n = rightTerm a q n := by
  have hqEuler := euler_prefix_ne_zero q
    (a := a) (b := a ^ 2) hq n
  have hnegA := hden n
  have hdiv : a ^ 2 * q ^ 2 / a ^ 2 = q ^ 2 := by
    field_simp [sq_ne_zero a ha]
  have hqpair := RNotes.PartII.Chapter02.Entry_2_3_1.finiteQPoch_mul_neg q q n
  have hapair := RNotes.PartII.Chapter02.Entry_2_3_1.finiteQPoch_mul_neg (a * q) q n
  have hneg : -(a * q) = -a * q := by ring
  have hsq : (a * q) ^ 2 = a ^ 2 * q ^ 2 := by ring
  rw [hneg, hsq] at hapair
  have hpos : Upstream.finiteQPoch (a * q) q n ≠ 0 := by
    intro hzero
    apply hb n
    rw [← hapair, hzero, zero_mul]
  have hratio :
      Upstream.finiteQPoch (a * q) q n *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) n /
          (Upstream.finiteQPoch q q n *
            Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n) =
        Upstream.finiteQPoch (-q) q n /
          Upstream.finiteQPoch (-a * q) q n := by
    rw [← hqpair, ← hapair]
    field_simp [hqEuler, hnegA, hpos]
  unfold rightInnerTerm rightTerm
  rw [hdiv]
  have hapow : a ^ n * (a ^ 2) ^ n = a ^ (3 * n) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [← hapow]
  rw [show
      Upstream.finiteQPoch (a * q) q n *
              Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              (1 - a * q ^ (2 * n + 1)) * a ^ n * (a ^ 2) ^ n *
              q ^ (n * (5 * n + 3) / 2) /
            (Upstream.finiteQPoch q q n *
              Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n) =
        (Upstream.finiteQPoch (a * q) q n *
              Upstream.finiteQPoch (q ^ 2) (q ^ 2) n /
            (Upstream.finiteQPoch q q n *
              Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n)) *
          ((1 - a * q ^ (2 * n + 1)) * a ^ n * (a ^ 2) ^ n *
            q ^ (n * (5 * n + 3) / 2)) by ring,
    hratio]
  ring

/-- The Entry 4.3.5 left series specializes termwise to the printed left
series. -/
theorem leftSeries_specialization
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.PartII.Chapter04.Entry_4_3_5.leftSeries a (a ^ 2) q =
      leftSeries a q := by
  unfold RNotes.PartII.Chapter04.Entry_4_3_5.leftSeries leftSeries
  exact tsum_congr (leftTerm_specialization a q ha hq)

/-- The Entry 4.3.5 inner right series specializes termwise to the printed
right series. -/
theorem rightInnerSeries_specialization
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1)
    (hden : denominatorAdmissible a q)
    (hb : bPrefixAdmissible (a ^ 2) q) :
    (∑' n : ℕ, rightInnerTerm a (a ^ 2) q n) = rightSeries a q := by
  unfold rightSeries
  exact tsum_congr (rightTerm_specialization a q ha hq hden hb)

/-- On the explicit ordinary specialization locus, Entry 4.3.6 is exactly
the source's `b=a^2` corollary of Entry 4.3.5. -/
theorem relationToSource (a q : ℂ) (h : literalDomain a q) :
    statement a q := by
  have hbPrefix := bPrefix_of_aInfinity a q h.1 h.2.2.2
  have h435Domain :
      RNotes.PartII.Chapter04.Entry_4_3_5.literalDomain a (a ^ 2) q :=
    ⟨h.1, sq_ne_zero a h.2.1, fun n => h.2.2.1 (2 * n + 1),
      hbPrefix, h.2.2.2⟩
  have h435 :=
    RNotes.PartII.Chapter04.Entry_4_3_5.entry435_literal_identity
      a (a ^ 2) q h435Domain
  unfold RNotes.PartII.Chapter04.Entry_4_3_5.statement
    RNotes.PartII.Chapter04.Entry_4_3_5.rightSeries at h435
  rw [leftSeries_specialization a q h.2.1 h.1] at h435
  have hpref :
      qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) /
          qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) = 1 :=
    div_self h.2.2.2
  rw [hpref, one_mul,
    rightInnerSeries_specialization a q h.2.1 h.1 h.2.2.1 hbPrefix] at h435
  exact h435

end

end RNotes.PartII.Chapter04.Entry_4_3_6


