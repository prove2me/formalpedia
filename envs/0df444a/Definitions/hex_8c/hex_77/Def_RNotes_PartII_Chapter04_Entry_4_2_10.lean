-- Prove2me | Definitions.hex_8c.hex_77.Def_RNotes_PartII_Chapter04_Entry_4_2_10
-- name    : RNotes_PartII_Chapter04_Entry_4_2_10
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:43:55.965779+00:00
-- url     : https://prove2.me/theorems/8c77dd5f-2cc9-52ed-a4d1-fea46693190c
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_10
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_10` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_10 of the rnote repository at ff7e780a.

import Definitions.hex_02.hex_cd.Def_RNotes_PartII_Chapter04_Entry_4_2_10_WatsonLimit
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.2.10

Entry 4.2.10 evaluates a unilateral series as `phi(q^3)/phi(-q^2)`.
The proof follows the source's terminating Watson specialization.  Exchanging
the fixed parameters `q` and `-1` preserves the finite theta side of Entry
4.2.7, while the transformed side produces the different source summand and
finite prefactor required here.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_10

open RNotes
open scoped BigOperators

/-- The disk `|q|<1` printed for Entry 4.2.10. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The `n`th unilateral summand in the source notation, including the
even-length denominator `(q;q)_(2n)`. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-1) (q ^ 2) n * q ^ (n * (n + 1)) /
    Upstream.finiteQPoch q q (2 * n)

/-- The unilateral series on the right side of Entry 4.2.10. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- The printed quotient identity, with convergence and ordinary-division
semantics supplied separately by `chapterDomain`. -/
noncomputable def statement (q : ℂ) : Prop :=
  Chapter03.Entry_3_6_4.phi (q ^ 3) /
      Chapter01.Entry_1_4_9.phiNeg (q ^ 2) =
    rightSeries q

/-- The source disk excludes every zero of the displayed finite denominator. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    ∀ n : ℕ, Upstream.finiteQPoch q q (2 * n) ≠ 0 := by
  intro n
  exact finiteEulerPochhammer_ne_zero q hq (2 * n)

/-- The limiting Watson summand is definitionally the source summand. -/
theorem sourceInfiniteTerm_eq_rightTerm (q : ℂ) (n : ℕ) :
    Watson.sourceInfiniteTerm q n = rightTerm q n := by
  rfl

/-- The Watson limit series and the source series agree term by term. -/
theorem sourceInfiniteSeries_eq_rightSeries (q : ℂ) :
    (∑' n : ℕ, Watson.sourceInfiniteTerm q n) = rightSeries q := by
  exact tsum_congr (sourceInfiniteTerm_eq_rightTerm q)

/-- Gauss's product formula shows that the printed denominator
`phi(-q^2)` is nonzero throughout the source disk. -/
theorem phiNeg_sq_ne_zero (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_9.phiNeg (q ^ 2) ≠ 0 :=
  Chapter01.Entry_1_7_13.phiNeg_ne_zero (q ^ 2)
    (Chapter01.Heine.norm_sq_lt_one q hq)

@[simp] theorem rightSeries_zero : rightSeries 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm, Upstream.finiteQPoch]
  · intro n hn
    simp [rightTerm, hn]

/-- For nonzero `q`, the source's Watson specialization gives the multiplied
form of the identity before division by `phi(-q^2)`.  The zero endpoint is
handled directly in `identity`. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Chapter03.Entry_3_6_4.phi (q ^ 3) =
      Chapter01.Entry_1_4_9.phiNeg (q ^ 2) * rightSeries q := by
  have hwatson := Watson.watsonLimitIdentity q hq0 hq
  have hq2 : ‖q ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one q hq
  rw [← RNotes.PartII.Chapter04.Entry_4_2_7.Watson.phi_cube_eq_theta_limit
      q hq,
    sourceInfiniteSeries_eq_rightSeries q] at hwatson
  rw [Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient (q ^ 2) hq2]
  exact hwatson

/-- Entry 4.2.10 exactly as printed.  Ordinary division is justified by the
nonvanishing theorem above, rather than by Lean's totalized inverse. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    simp [statement, Chapter03.Entry_3_6_4.phi_zero,
      Chapter01.Entry_1_4_9.phiNeg, ramanujanTheta_right_zero]
  · unfold statement
    exact (div_eq_iff (phiNeg_sq_ne_zero q hq)).2 (by
      simpa [mul_comm] using relationToSource q hq hq0)

end RNotes.PartII.Chapter04.Entry_4_2_10


