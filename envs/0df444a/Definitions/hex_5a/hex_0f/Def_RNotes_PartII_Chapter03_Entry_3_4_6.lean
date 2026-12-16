-- Prove2me | Definitions.hex_5a.hex_0f.Def_RNotes_PartII_Chapter03_Entry_3_4_6
-- name    : RNotes_PartII_Chapter03_Entry_3_4_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:38:40.029781+00:00
-- url     : https://prove2.me/theorems/5a0f5de9-686d-597b-b028-f88ccbc380bd
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_6
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_6 of the rnote repository at ff7e780a.

import Definitions.hex_d9.hex_47.Def_RNotes_PartII_Chapter01_Entry_1_4_16
import Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3
import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.4.6

Entry 3.4.6 (p. 22) is equation (3.4.10):

```text
  sum n >= 1, q^(2*n^2-n)/(q;q^2)_n
    + sum n >= 0, (-1)^n (q;q^2)_n q^(n^2+n)
  = (q^2;q^2)_infinity^2
      * sum n >= 0, q^(n(n+1)/2)/(q;q)_n^2.
```

The source joins the two sums into a bilateral series, specializes Bailey's
`2psi2` transformation (3.2.3), lets its auxiliary parameter tend to zero,
and then applies Entries 1.5.3 and 1.4.9.  The same limiting transformation
is already encoded, without singular parameters, by Entry 1.4.16 at `a=1`:
its left branch is the second sum, its even right branch is the transformed
series from Entry 1.5.3, and its odd right branch is the first sum after the
index shift `n -> n+1`.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_6

open RNotes

/-- The chapter-wide open unit disk. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The first source summand after writing its index as `n+1`. -/
noncomputable def firstTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n ^ 2 + 3 * n + 1) /
    Upstream.finiteQPoch q (q ^ 2) (n + 1)

/-- The first sum in (3.4.10), reindexed from `n>=1` to `n>=0`. -/
noncomputable def firstSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, firstTerm q n

/-- The summand in the second source series. -/
noncomputable def secondTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch q (q ^ 2) n *
    q ^ (n ^ 2 + n)

/-- The second sum in (3.4.10). -/
noncomputable def secondSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, secondTerm q n

/-- The summand on the right of (3.4.10). -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular n /
    (Upstream.finiteQPoch q q n) ^ 2

/-- The series multiplied by `(q^2;q^2)_infinity^2`. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- Entry 3.4.6 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  firstSeries q + secondSeries q =
    qPochhammerInfinity (q ^ 2) (q ^ 2) ^ 2 * rightSeries q

/-! ## Specialization of Entry 1.4.16 -/

/-- The first `2n+1` Euler factors split into the first `n+1` odd factors
and the first `n` even factors. -/
theorem finiteEuler_odd_even (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch q q (2 * n + 1) =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
        Upstream.finiteQPoch q (q ^ 2) (n + 1) := by
  have hodd := Chapter01.Entry_1_4_6.finiteEuler_odd_split q n
  have hshift := finiteQPoch_add q (q ^ 2) 1 n
  have hshift' :
      Upstream.finiteQPoch q (q ^ 2) (n + 1) =
        (1 - q) * Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
    simpa [Upstream.finiteQPoch, Nat.add_comm,
      show q * q ^ 2 = q ^ 3 by ring] using hshift
  rw [hodd, hshift']
  ring

/-- At `a=1`, the left summand of Entry 1.4.16 is the second summand of
Entry 3.4.6. -/
theorem specializedLeftTerm (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Chapter01.Entry_1_4_16.leftTerm 1 q n = secondTerm q n := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hQ n
  rw [Chapter01.Entry_1_4_16.leftTerm, secondTerm, one_mul,
    Chapter01.Entry_1_4_2.finite_euler_even_odd,
    show n * (n + 1) = n ^ 2 + n by ring]
  field_simp [hEuler]

/-- Hence the specialized left series is exactly the second source series. -/
theorem specializedLeftSeries (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_16.leftSeries 1 q = secondSeries q := by
  rw [Chapter01.Entry_1_4_16.leftSeries, secondSeries]
  exact tsum_congr (specializedLeftTerm q hq)

/-- The even right branch of Entry 1.4.16 at `a=1` is the left series in
Entry 1.5.3. -/
theorem specializedFirstRightTerm
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Chapter01.Entry_1_4_16.firstRightTerm 1 q n =
      Chapter01.Entry_1_5_3.leftTerm q n := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hOdd :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      q (q ^ 2) hq hQ n
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hQ n
  rw [Chapter01.Entry_1_4_16.firstRightTerm,
    Chapter01.Entry_1_5_3.leftTerm, one_mul,
    Chapter01.Entry_1_4_2.finite_euler_even_odd]
  field_simp [hOdd, hEuler]

/-- The corresponding even right series is the Entry 1.5.3 series. -/
theorem specializedFirstRightSeries (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_16.firstRightSeries 1 q =
      Chapter01.Entry_1_5_3.leftSeries q := by
  rw [Chapter01.Entry_1_4_16.firstRightSeries,
    Chapter01.Entry_1_5_3.leftSeries]
  exact tsum_congr (specializedFirstRightTerm q hq)

/-- The odd right branch of Entry 1.4.16 at `a=1` is the reindexed first
source summand. -/
theorem specializedSecondRightTerm
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Chapter01.Entry_1_4_16.secondRightTerm 1 q n = firstTerm q n := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hQ n
  have hOdd :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      q (q ^ 2) hq hQ (n + 1)
  rw [Chapter01.Entry_1_4_16.secondRightTerm, firstTerm, one_mul,
    finiteEuler_odd_even]
  field_simp [hEuler, hOdd]

/-- The odd right series is the first source series. -/
theorem specializedSecondRightSeries (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_16.secondRightSeries 1 q = firstSeries q := by
  rw [Chapter01.Entry_1_4_16.secondRightSeries, firstSeries]
  exact tsum_congr (specializedSecondRightTerm q hq)

/-- The limiting Bailey transformation used by the source, expressed in a
nonsingular product-multiplied form.  Entry 1.4.16 at `a=1` supplies exactly
the same three unilateral series. -/
theorem sourceTransformation {q : ℂ} (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) *
        (firstSeries q + secondSeries q) =
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
        Chapter01.Entry_1_5_3.leftSeries q := by
  have hsource := Chapter01.Entry_1_4_16.identity 1 q hq
  rw [Chapter01.Entry_1_4_16.statement,
    specializedLeftSeries q hq,
    specializedFirstRightSeries q hq,
    specializedSecondRightSeries q hq,
    one_mul, one_mul] at hsource
  calc
    qPochhammerInfinity q (q ^ 2) *
          (firstSeries q + secondSeries q) =
        qPochhammerInfinity q (q ^ 2) * secondSeries q +
          qPochhammerInfinity q (q ^ 2) * firstSeries q := by ring
    _ = (qPochhammerInfinity (q ^ 2) (q ^ 2) *
          Chapter01.Entry_1_5_3.leftSeries q -
            qPochhammerInfinity q (q ^ 2) * firstSeries q) +
          qPochhammerInfinity q (q ^ 2) * firstSeries q := by rw [hsource]
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          Chapter01.Entry_1_5_3.leftSeries q := by ring

/-! ## Entries 1.5.3 and 1.4.9 -/

/-- The alternating series in Entry 1.5.3 is definitionally the right series
in Entry 1.4.9. -/
theorem alternatingSeries_eq (q : ℂ) :
    Chapter01.Entry_1_5_3.rightSeries q =
      Chapter01.Entry_1_4_9.rightSeries q := by
  rw [Chapter01.Entry_1_5_3.rightSeries,
    Chapter01.Entry_1_4_9.rightSeries]
  exact tsum_congr fun n => by
    rfl

/-- Our right series is definitionally the left series in Entry 1.4.9. -/
theorem rightSeries_eq (q : ℂ) :
    rightSeries q = Chapter01.Entry_1_4_9.leftSeries q := by
  rw [rightSeries, Chapter01.Entry_1_4_9.leftSeries]
  exact tsum_congr fun n => by
    rfl

/-- Jacobi's product for `phi(-q)` in the residue classes modulo two. -/
theorem phiNeg_eq_product {q : ℂ} (hq : chapterDomain q) :
    Chapter01.Entry_1_4_9.phiNeg q =
      qPochhammerInfinity q (q ^ 2) ^ 2 *
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst q
    simp [Chapter01.Entry_1_4_9.phiNeg, ramanujanTheta_right_zero,
      qPochhammerInfinity, qPochhammerFactor]
  · have hQ : ‖(-q) * (-q)‖ < 1 := by
      simpa [show (-q) * (-q) = q ^ 2 by ring] using
        Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
    have htheta := ramanujanTheta_eq_thetaProduct (-q) (-q)
      (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr hq0) hQ
    simpa [Chapter01.Entry_1_4_9.phiNeg, ramanujanThetaProduct, pow_two,
      show (-q) * (-q) = q ^ 2 by ring] using htheta

/-- Entry 1.5.3 followed by Entry 1.4.9 converts the transformed series into
the right series of (3.4.10), with all product factors retained. -/
theorem transformedSeries_eq_rightSeries {q : ℂ} (hq : chapterDomain q) :
    Chapter01.Entry_1_5_3.leftSeries q =
      qPochhammerInfinity q (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 2) * rightSeries q := by
  have hodd : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  have h153 := Chapter01.Entry_1_5_3.identity q hq
  have h149 := Chapter01.Entry_1_4_9.identity q hq
  rw [Chapter01.Entry_1_5_3.statement] at h153
  rw [Chapter01.Entry_1_4_9.statement] at h149
  apply mul_left_cancel₀ hodd
  calc
    qPochhammerInfinity q (q ^ 2) *
          Chapter01.Entry_1_5_3.leftSeries q =
        Chapter01.Entry_1_5_3.rightSeries q := h153
    _ = Chapter01.Entry_1_4_9.rightSeries q := alternatingSeries_eq q
    _ = Chapter01.Entry_1_4_9.phiNeg q *
          Chapter01.Entry_1_4_9.leftSeries q := h149.symm
    _ = qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (q ^ 2) (q ^ 2) * rightSeries q) := by
      rw [phiNeg_eq_product hq, rightSeries_eq]
      ring

/-- Ramanujan's equation (3.4.10) on the full chapter disk. -/
theorem statement_of_chapterDomain {q : ℂ} (hq : chapterDomain q) :
    statement q := by
  have hodd : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  rw [statement]
  apply mul_left_cancel₀ hodd
  calc
    qPochhammerInfinity q (q ^ 2) *
          (firstSeries q + secondSeries q) =
        qPochhammerInfinity (q ^ 2) (q ^ 2) *
          Chapter01.Entry_1_5_3.leftSeries q := sourceTransformation hq
    _ = qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity (q ^ 2) (q ^ 2) ^ 2 * rightSeries q) := by
      rw [transformedSeries_eq_rightSeries hq]
      ring

end RNotes.PartII.Chapter03.Entry_3_4_6


