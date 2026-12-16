-- Prove2me | Definitions.hex_0b.hex_5e.Def_RNotes_PartII_Chapter04_Entry_4_2_14
-- name    : RNotes_PartII_Chapter04_Entry_4_2_14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:18:41.712209+00:00
-- url     : https://prove2.me/theorems/0b5e860e-aabd-50f1-ad8c-6952d6f60f60
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_14
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_14` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_14 of the rnote repository at ff7e780a.

import Definitions.hex_da.hex_76.Def_RNotes_PartII_Chapter04_Entry_4_2_14_WatsonLimit
import Definitions.hex_cc.hex_cc.Def_RNotes_PartII_Chapter04_Entry_4_2_11

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.2.14

Entry 4.2.14, notebook page 41 and printed page 88, states

    (1 / psi(q)) * sum n>=0,
      (-1)^n q^(3n^2+2n) (1+q^(2n+1))
      = sum n>=0,
        (-1)^n (q;q^2)_n q^(n(n+2)) / (q^2;q^2)_n^2.

The proof follows the printed terminating Watson specialization.  The two
infinite parameters are taken to their common reciprocal endpoint before the
termination index tends to infinity, so all pole avoidance remains explicit.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_14

open RNotes
open scoped BigOperators

def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

/-- The alternating theta-like summand on the left of the printed identity. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (2 * n + 1))

/-- The unilateral theta-like series on the left of Entry 4.2.14. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The basic hypergeometric summand on the right of the printed identity. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch q (q ^ 2) n *
      q ^ (n * (n + 2)) /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) ^ 2

/-- The unilateral basic hypergeometric series on the right. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- Entry 4.2.14 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  (1 / Chapter01.Entry_1_6_6.psi q) * leftSeries q = rightSeries q

/-- The source disk excludes every zero of the squared finite Euler
denominator. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    ∀ n : ℕ, (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) ^ 2 ≠ 0 := by
  intro n
  exact pow_ne_zero 2
    (finiteEulerPochhammer_ne_zero (q ^ 2)
      (Chapter04.Entry_4_2_7.norm_sq_lt_one q hq) n)

/-- The Watson source summand is definitionally the printed right summand. -/
theorem sourceInfiniteTerm_eq_rightTerm (q : ℂ) (n : ℕ) :
    Watson.sourceInfiniteTerm q n = rightTerm q n := rfl

/-- The transformed Watson series is the right series in the source display. -/
theorem sourceInfiniteSeries_eq_rightSeries (q : ℂ) :
    (∑' n : ℕ, Watson.sourceInfiniteTerm q n) = rightSeries q := by
  exact tsum_congr (sourceInfiniteTerm_eq_rightTerm q)

/-- The signed finite-theta limit is exactly the unilateral series printed on
the left. -/
theorem thetaInfiniteTerm_eq_leftTerm (q : ℂ) (n : ℕ) :
    Watson.thetaInfiniteTerm q n = leftTerm q n := by
  unfold Watson.thetaInfiniteTerm
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.thetaInfiniteTerm leftTerm
  ring

/-- The limiting theta kernel is the printed left series. -/
theorem thetaInfiniteSeries_eq_leftSeries (q : ℂ) :
    (∑' n : ℕ, Watson.thetaInfiniteTerm q n) = leftSeries q := by
  exact tsum_congr (thetaInfiniteTerm_eq_leftTerm q)

/-- The limiting Watson prefactor is Gauss's product for `psi`. -/
theorem specializedPrefactor_eq_psi
    (q : ℂ) (hq : chapterDomain q) :
    (1 + q) *
        (qPochhammerInfinity (q ^ 4) (q ^ 2) /
          qPochhammerInfinity (q ^ 3) (q ^ 2)) =
      Chapter01.Entry_1_6_6.psi q :=
  Chapter04.Entry_4_2_11.specializedPrefactor_eq_psi q hq

/-- Gauss's product makes the printed reciprocal ordinary division on the
source disk. -/
theorem psi_ne_zero (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_6_6.psi q ≠ 0 :=
  Chapter04.Entry_4_2_11.psi_ne_zero q hq

@[simp] theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    simp [leftTerm, hn]

@[simp] theorem rightSeries_zero : rightSeries 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm, Upstream.finiteQPoch]
  · intro n hn
    simp [rightTerm, hn]

theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    leftSeries q = Chapter01.Entry_1_6_6.psi q * rightSeries q := by
  have hwatson := Watson.watsonLimitIdentity q hq0 hq
  rw [thetaInfiniteSeries_eq_leftSeries q,
    specializedPrefactor_eq_psi q hq,
    sourceInfiniteSeries_eq_rightSeries q] at hwatson
  simpa [mul_comm] using hwatson

/-- Entry 4.2.14 with the reciprocal justified by product nonvanishing; the
endpoint `q=0` is proved directly because Watson's reciprocal path uses
`q != 0`. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct 0 (by
      norm_num [Chapter01.Entry_1_6_6.chapterDomain])
    have hpsi0 : Chapter01.Entry_1_6_6.psi 0 = 1 := by
      simpa [Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base] using hpsi
    simp [statement, hpsi0]
  · unfold statement
    rw [one_div]
    exact (inv_mul_eq_iff_eq_mul₀ (psi_ne_zero q hq)).2
      (by simpa [mul_comm] using relationToSource q hq hq0)

end RNotes.PartII.Chapter04.Entry_4_2_14


