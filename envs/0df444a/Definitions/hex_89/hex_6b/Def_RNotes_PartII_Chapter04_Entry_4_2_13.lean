-- Prove2me | Definitions.hex_89.hex_6b.Def_RNotes_PartII_Chapter04_Entry_4_2_13
-- name    : RNotes_PartII_Chapter04_Entry_4_2_13
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:18:38.241423+00:00
-- url     : https://prove2.me/theorems/896bf996-009a-5959-a8cc-1d512ef77e86
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_13
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_13` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_13 of the rnote repository at ff7e780a.

import Definitions.hex_22.hex_93.Def_RNotes_PartII_Chapter04_Entry_4_2_13_WatsonLimit
import Definitions.hex_cc.hex_cc.Def_RNotes_PartII_Chapter04_Entry_4_2_11
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.2.13

Entry 4.2.13, notebook page 35 and printed page 88, states

    f(q,q^5) / phi(-q^2) = sum n>=0,
      (-q^2;q^2)_n q^(n(n+1)) / (q;q)_(2n+1).

The formal proof follows the printed terminating Watson specialization.  The
finite theta side is shared with Entry 4.2.11 after exchanging two symmetric
Watson parameters; the transformed side and its odd Euler denominator are
proved separately.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_13

open RNotes
open scoped BigOperators

/-- The source disk inherited by the entries in Section 4.2. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The `n`th unilateral summand, with the odd-length Euler denominator
printed in Entry 4.2.13. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n * (n + 1)) /
    Upstream.finiteQPoch q q (2 * n + 1)

/-- The unilateral source series. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- The printed quotient, separated from the nonvanishing theorem that gives
its division ordinary complex-analytic meaning. -/
noncomputable def statement (q : ℂ) : Prop :=
  ramanujanTheta q (q ^ 5) /
      Chapter01.Entry_1_4_9.phiNeg (q ^ 2) =
    rightSeries q

/-- The source disk excludes every zero of `(q;q)_(2n+1)`. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    ∀ n : ℕ, Upstream.finiteQPoch q q (2 * n + 1) ≠ 0 := by
  intro n
  exact finiteEulerPochhammer_ne_zero q hq (2 * n + 1)

/-- The Watson-limit summand is definitionally the printed source summand. -/
theorem sourceInfiniteTerm_eq_rightTerm (q : ℂ) (n : ℕ) :
    Watson.sourceInfiniteTerm q n = rightTerm q n := rfl

/-- The analytic source series is the series exposed by the public statement. -/
theorem sourceInfiniteSeries_eq_rightSeries (q : ℂ) :
    (∑' n : ℕ, Watson.sourceInfiniteTerm q n) = rightSeries q := by
  exact tsum_congr (sourceInfiniteTerm_eq_rightTerm q)

/-- The shifted numerator of the limiting Watson prefactor is exactly the
Euler product `(q^2;q^2)_infinity`; hence the prefactor is `phi(-q^2)`. -/
theorem specializedPrefactor_eq_phiNeg
    (q : ℂ) (hq : chapterDomain q) :
    (1 - q ^ 2) *
        (qPochhammerInfinity (q ^ 4) (q ^ 2) /
          qPochhammerInfinity (-(q ^ 2)) (q ^ 2)) =
      Chapter01.Entry_1_4_9.phiNeg (q ^ 2) := by
  have hQ : ‖q ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one q hq
  have hden : qPochhammerInfinity (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-(q ^ 2)) (q ^ 2) (by simpa using hQ) hQ
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (q ^ 2) (q ^ 2) hQ 1
  simp [Upstream.finiteQPoch] at hsplit
  rw [Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient (q ^ 2) hQ,
    hsplit]
  field_simp [hden]

/-- Gauss's product quotient is nonzero on the source disk, so the displayed
division never uses Lean's totalized value at zero. -/
theorem phiNeg_sq_ne_zero (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_9.phiNeg (q ^ 2) ≠ 0 :=
  Chapter01.Entry_1_7_13.phiNeg_ne_zero (q ^ 2)
    (Chapter01.Heine.norm_sq_lt_one q hq)

/-- At the endpoint omitted by the reciprocal Watson path, only the zeroth
summand survives. -/
@[simp] theorem rightSeries_zero : rightSeries 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm, Upstream.finiteQPoch]
  · intro n hn
    simp [rightTerm, hn]

/-- For `q != 0`, the source's Watson specialization gives the
denominator-cleared identity.  The omitted zero endpoint is proved directly
in `identity`. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta q (q ^ 5) =
      Chapter01.Entry_1_4_9.phiNeg (q ^ 2) * rightSeries q := by
  have hwatson := Watson.watsonLimitIdentity q hq0 hq
  rw [RNotes.PartII.Chapter04.Entry_4_2_11.thetaInfiniteSeries_eq_theta q hq,
    specializedPrefactor_eq_phiNeg q hq,
    sourceInfiniteSeries_eq_rightSeries q] at hwatson
  exact hwatson

/-- Entry 4.2.13 exactly as printed, with all convergence and denominator
conditions discharged on `|q|<1`. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    simp [statement, Chapter01.Entry_1_4_9.phiNeg,
      ramanujanTheta_right_zero]
  · unfold statement
    exact (div_eq_iff (phiNeg_sq_ne_zero q hq)).2 (by
      simpa [mul_comm] using relationToSource q hq hq0)

end RNotes.PartII.Chapter04.Entry_4_2_13


