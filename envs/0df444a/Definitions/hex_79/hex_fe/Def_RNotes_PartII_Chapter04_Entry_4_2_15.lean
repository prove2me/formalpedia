-- Prove2me | Definitions.hex_79.hex_fe.Def_RNotes_PartII_Chapter04_Entry_4_2_15
-- name    : RNotes_PartII_Chapter04_Entry_4_2_15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:11:09.766454+00:00
-- url     : https://prove2.me/theorems/79feb165-1f06-513f-8f95-8f1be3db6c94
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_15
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_15` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_15 of the rnote repository at ff7e780a.

import Definitions.hex_f6.hex_b6.Def_RNotes_PartII_Chapter01_Entry_1_7_11

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.2.15

Entry 4.2.15, notebook page 41 and printed pages 88--89, states

    psi(q^4) / f(q,q^7) = sum n>=0,
      (-1)^n (q;q^2)_n q^(n^2) / (q^2;q^2)_n.

The source obtains the identity from Watson's transformation with base `q^2`,
`alpha -> 1`, `delta=q`, and the other three free parameters and terminating
index tending to infinity. It also observes that the statement is exactly
Entry 1.7.11 in the reverse orientation. That earlier entry has an independent
Heine-endpoint proof, so the public theorem reuses the already-audited
canonical identity rather than repeating Watson.

The printed Watson intermediate double-counts its zeroth term and is one more
than the bilateral theta used on the following page. The declarations below
certify that defect separately from the unchanged final identity.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_15

open RNotes

/-- The source convergence disk. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The unilateral summand printed in Entry 4.2.15. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch q (q ^ 2) n * q ^ (n ^ 2) /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The unilateral series printed on the right. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- The unilateral theta expression in the proof's intermediate display. -/
noncomputable def printedIntermediateLeft (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (4 * n ^ 2 - n) * (1 + q ^ (2 * n))

/-- The transformed side in the proof's intermediate display. -/
noncomputable def printedIntermediateRight (q : ℂ) : ℂ :=
  (qPochhammerInfinity (q ^ 2) (q ^ 2) /
      qPochhammerInfinity q (q ^ 2)) * rightSeries q

/-- Entry 4.2.15 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  Chapter01.Entry_1_6_6.psi (q ^ 4) / ramanujanTheta q (q ^ 7) =
    rightSeries q

theorem rightTerm_eq_entry1711 (q : ℂ) (n : ℕ) :
    rightTerm q n = Chapter01.Entry_1_7_11.leftTerm q n :=
  rfl

theorem rightSeries_eq_entry1711 (q : ℂ) :
    rightSeries q = Chapter01.Entry_1_7_11.leftSeries q := by
  exact tsum_congr (rightTerm_eq_entry1711 q)

/-- The left side of the proof's intermediate display has constant term two:
the two monomials coincide when `n=0`. -/
theorem printedIntermediateLeft_zero : printedIntermediateLeft 0 = 2 := by
  rw [printedIntermediateLeft, tsum_eq_single 0]
  · norm_num
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hexponent : 0 < 4 * n ^ 2 - n := by
      apply Nat.sub_pos_iff_lt.mpr
      have hsq : n ≤ n ^ 2 :=
        le_self_pow (Nat.succ_le_iff.mpr hnpos) (by norm_num)
      nlinarith
    rw [zero_pow (Nat.ne_of_gt hexponent)]
    ring

/-- The transformed side of the same display has constant term one. -/
theorem printedIntermediateRight_zero : printedIntermediateRight 0 = 1 := by
  rw [printedIntermediateRight, rightSeries_eq_entry1711,
    Chapter01.Entry_1_7_11.leftSeries_zero]
  simp [qPochhammerInfinity, qPochhammerFactor]

/-- The Watson intermediate displayed in the source is false as printed. The
correct theta dissection subtracts the duplicated zeroth term. -/
theorem printedIntermediate_false_at_zero :
    printedIntermediateLeft 0 ≠ printedIntermediateRight 0 := by
  rw [printedIntermediateLeft_zero, printedIntermediateRight_zero]
  norm_num

/-- The disk excludes every finite Euler denominator in the source series. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    ∀ n : ℕ, Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0 := by
  exact finiteEulerPochhammer_ne_zero (q ^ 2)
    (Chapter01.Entry_1_7_11.norm_sq_lt_one q hq)

/-- The theta denominator has ordinary quotient semantics on the source disk. -/
theorem theta_ne_zero (q : ℂ) (hq : chapterDomain q) :
    ramanujanTheta q (q ^ 7) ≠ 0 :=
  Chapter01.Entry_1_7_11.theta17_ne_zero q hq

/-- The book explicitly identifies Entry 4.2.15 with Entry 1.7.11; only the
orientation of the displayed equality changes. -/
theorem relationToSource (q : ℂ) :
    statement q ↔ Chapter01.Entry_1_7_11.statement q := by
  rw [statement, Chapter01.Entry_1_7_11.statement,
    rightSeries_eq_entry1711]
  exact eq_comm

/-- Entry 4.2.15 on the complete printed disk, using the independent
Heine-endpoint proof already registered for the identical Entry 1.7.11. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  rw [relationToSource]
  exact Chapter01.Entry_1_7_11.identity q hq

end RNotes.PartII.Chapter04.Entry_4_2_15


