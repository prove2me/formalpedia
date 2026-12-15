-- Prove2me | Definitions.hex_b1.hex_fd.Def_RNotes_PartII_Chapter03_Entry_3_5_2
-- name    : RNotes_PartII_Chapter03_Entry_3_5_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:31:29.749602+00:00
-- url     : https://prove2.me/theorems/b1fd4e68-c0e0-50f0-97e6-a099c36ee773
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_5_2
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_5_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 30 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_5_2 of the rnote repository at acdddf1a.

import Definitions.hex_2c.hex_48.Def_RNotes_PartII_Chapter03_Entry_3_5_1
import Definitions.hex_2c.hex_dd.Def_RNotes_PartII_Chapter02_Entry_2_3_4
import Definitions.hex_75.hex_0e.Def_RNotes_Upstream_RogersRamanujanSecond

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.5.2

Entry 3.5.2 (p. 48), equations (3.5.3)--(3.5.4), is

```text
  (q^2;q^2)_infinity * sum n >= 0, q^(n^2+n)/(q;q)_n
    = sum n in Z, (-1)^n q^(15*n^2+4*n) (1+q^(10*n+3)).
```

It is the second Rogers--Ramanujan identity followed by the quintuple
product identity at base `q^10`.  As in Entry 3.5.1, the two total bilateral
exponents are kept separately so that the removable endpoint `q=0` is
literal.
-/

namespace RNotes.PartII.Chapter03.Entry_3_5_2

open RNotes

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2 + n) / Upstream.finiteQPochhammer q n

def firstExponent (n : ℤ) : ℤ :=
  15 * n ^ 2 + 4 * n

def secondExponent (n : ℤ) : ℤ :=
  15 * n ^ 2 + 14 * n + 3

theorem firstExponent_nonneg (n : ℤ) : 0 ≤ firstExponent n := by
  rw [firstExponent, show 15 * n ^ 2 + 4 * n = n * (15 * n + 4) by ring]
  by_cases hn : 0 ≤ n
  · exact mul_nonneg hn (by nlinarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)

theorem firstExponent_pos_of_ne_zero
    (n : ℤ) (hn0 : n ≠ 0) : 0 < firstExponent n := by
  rw [firstExponent, show 15 * n ^ 2 + 4 * n = n * (15 * n + 4) by ring]
  by_cases hn : 0 < n
  · exact mul_pos hn (by nlinarith)
  · have hnneg : n < 0 := lt_of_le_of_ne (by omega) hn0
    exact mul_pos_of_neg_of_neg hnneg (by nlinarith)

theorem secondExponent_pos (n : ℤ) : 0 < secondExponent n := by
  rw [secondExponent,
    show 15 * n ^ 2 + 14 * n + 3 = n * (15 * n + 14) + 3 by ring]
  by_cases hn : 0 ≤ n
  · nlinarith [mul_nonneg hn (by nlinarith : 0 ≤ 15 * n + 14)]
  · have hn0 : n ≤ 0 := (lt_of_not_ge hn).le
    have hlinear : 15 * n + 14 ≤ 0 := by nlinarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn0 hlinear]

noncomputable def rightTerm (q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n *
    (q ^ firstExponent n + q ^ secondExponent n)

noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℤ, rightTerm q n

noncomputable def statement (q : ℂ) : Prop :=
  qPochhammerInfinity (q ^ 2) (q ^ 2) * leftSeries q =
    rightSeries q

theorem leftSeries_eq_rogersRamanujan (q : ℂ) :
    leftSeries q = Upstream.rogersRamanujanSecondSeries q := by
  rw [leftSeries, Upstream.rogersRamanujanSecondSeries_eq_tsum]

/-! ## Bilateral series and the quintuple specialization -/

private theorem two_mul_thetaForwardInteger (n : ℤ) :
    2 * thetaForwardInteger n = n * (n + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

private theorem two_mul_thetaBackwardInteger (n : ℤ) :
    2 * thetaBackwardInteger n = n * (n - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1 <;> (try rfl)
    ring
  exact Int.ediv_mul_cancel hdiv

private theorem firstThetaWeight (n : ℤ) :
    19 * thetaForwardInteger n + 11 * thetaBackwardInteger n =
      firstExponent n := by
  rw [firstExponent]
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n]

private theorem secondThetaWeight (n : ℤ) :
    29 * thetaForwardInteger n + thetaBackwardInteger n + 3 =
      secondExponent n := by
  rw [secondExponent]
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n]

theorem firstThetaTerm_eq
    (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    ramanujanThetaTerm (-(q ^ 19)) (-(q ^ 11)) n =
      (-1 : ℂ) ^ n * q ^ firstExponent n := by
  rw [Entry_3_5_1.ramanujanThetaTerm_neg_powers q hq0 19 11 n]
  norm_num
  rw [firstThetaWeight]
  exact Or.inl rfl

theorem secondThetaTerm_eq
    (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    q ^ 3 * ramanujanThetaTerm (-(q ^ 29)) (-q) n =
      (-1 : ℂ) ^ n * q ^ secondExponent n := by
  rw [show (-q : ℂ) = -(q ^ 1) by simp,
    Entry_3_5_1.ramanujanThetaTerm_neg_powers q hq0 29 1 n]
  norm_num
  nth_rewrite 1 [show (q ^ 3 : ℂ) = q ^ (3 : ℤ) by rfl]
  rw [show
      q ^ (3 : ℤ) *
          ((-1 : ℂ) ^ n *
            q ^ (29 * thetaForwardInteger n + thetaBackwardInteger n)) =
        (-1 : ℂ) ^ n *
          (q ^ (29 * thetaForwardInteger n + thetaBackwardInteger n) *
            q ^ (3 : ℤ)) by ring]
  rw [← zpow_add₀ hq0, secondThetaWeight]

theorem rightSeries_eq_thetaSum
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    rightSeries q =
      ramanujanTheta (-(q ^ 19)) (-(q ^ 11)) +
        q ^ 3 * ramanujanTheta (-(q ^ 29)) (-q) := by
  have hq30 : ‖q ^ 30‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsum1 : Summable
      (ramanujanThetaTerm (-(q ^ 19)) (-(q ^ 11))) := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [show (-(q ^ 19)) * (-(q ^ 11)) = q ^ 30 by ring]
    exact hq30
  have hsum2 : Summable
      (ramanujanThetaTerm (-(q ^ 29)) (-q)) := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [show (-(q ^ 29)) * (-q) = q ^ 30 by ring]
    exact hq30
  rw [rightSeries]
  calc
    (∑' n : ℤ, rightTerm q n) =
        ∑' n : ℤ,
          (ramanujanThetaTerm (-(q ^ 19)) (-(q ^ 11)) n +
            q ^ 3 * ramanujanThetaTerm (-(q ^ 29)) (-q) n) := by
      apply tsum_congr
      intro n
      rw [rightTerm, firstThetaTerm_eq q hq0 n,
        secondThetaTerm_eq q hq0 n]
      ring
    _ = (∑' n : ℤ,
          ramanujanThetaTerm (-(q ^ 19)) (-(q ^ 11)) n) +
        ∑' n : ℤ,
          q ^ 3 * ramanujanThetaTerm (-(q ^ 29)) (-q) n := by
      exact hsum1.tsum_add (hsum2.mul_left (q ^ 3))
    _ = ramanujanTheta (-(q ^ 19)) (-(q ^ 11)) +
        q ^ 3 * ramanujanTheta (-(q ^ 29)) (-q) := by
      rw [tsum_mul_left]
      rfl

noncomputable def quintupleProduct (q : ℂ) : ℂ :=
  Upstream.quintupleTheoremProduct (q ^ 10) (-(q ^ 3)⁻¹)

theorem rightSeries_eq_quintupleSeries
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    rightSeries q =
      Upstream.quintupleTheoremSeries (q ^ 10) (-(q ^ 3)⁻¹) := by
  have hq10 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsub :=
    RNotes.PartI.Chapter01.Entry_1_2_1.quintupleTheoremSeries_substitution
      q (q ^ 3) hq0 (pow_ne_zero 3 hq0) (by
        rw [RNotes.PartI.Chapter01.Entry_1_2_1.sourceDomain]
        simpa only [show q * (q ^ 3) ^ 3 = q ^ 10 by ring] using hq10)
  have hbase : q * (q ^ 3) ^ 3 = q ^ 10 := by ring
  have hfirstA : -(q ^ 2 * (q ^ 3) ^ 3) = -(q ^ 11) := by ring
  have hfirstB : -(q * (q ^ 3) ^ 6) = -(q ^ 19) := by ring
  have hsecondB : -(q ^ 2 * (q ^ 3) ^ 9) = -(q ^ 29) := by ring
  rw [RNotes.PartI.Chapter01.Entry_1_2_1.lhs] at hsub
  rw [hbase, hfirstA, hfirstB, hsecondB] at hsub
  rw [rightSeries_eq_thetaSum q hq hq0]
  rw [RNotes.PartII.Chapter02.Entry_2_3_4.ramanujanTheta_symm
      (-(q ^ 19)) (-(q ^ 11)),
    RNotes.PartII.Chapter02.Entry_2_3_4.ramanujanTheta_symm
      (-(q ^ 29)) (-q)]
  exact hsub.symm

/-! ## Product normalization -/

theorem quintupleProduct_formula
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q =
      qPochhammerInfinity (q ^ 10) (q ^ 10) *
        qPochhammerInfinity (-(q ^ 7)) (q ^ 10) *
        qPochhammerInfinity (-(q ^ 3)) (q ^ 10) *
        qPochhammerInfinity (q ^ 4) (q ^ 20) *
        qPochhammerInfinity (q ^ 16) (q ^ 20) := by
  have hq10 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hproduct :=
    Upstream.quintupleTheoremProduct_eq_qPochhammer
      (q ^ 10) (-(q ^ 3)⁻¹) hq10
  have hzq : (-(q ^ 3)⁻¹) * q ^ 10 = -(q ^ 7) := by
    field_simp [hq0]
  have hzinv : (-(q ^ 3)⁻¹ : ℂ)⁻¹ = -(q ^ 3) := by
    field_simp [hq0]
  have hzsq : (-(q ^ 3)⁻¹) ^ 2 * q ^ 10 = q ^ 4 := by
    field_simp [hq0]
  have hzinvsq : (-(q ^ 3)⁻¹ : ℂ)⁻¹ ^ 2 * q ^ 10 = q ^ 16 := by
    field_simp [hq0]
  have hbase : (q ^ 10) ^ 2 = q ^ 20 := by ring
  rw [quintupleProduct]
  rw [hproduct, hzq, hzsq, hzinvsq, hzinv, hbase]

theorem modFiveProduct_two_formula (q : ℂ) :
    Upstream.modFiveProduct q 2 =
      qPochhammerInfinity (q ^ 2) (q ^ 5) :=
  Upstream.modFiveProduct_eq_qPochhammer q 2

theorem modFiveProduct_three_formula (q : ℂ) :
    Upstream.modFiveProduct q 3 =
      qPochhammerInfinity (q ^ 3) (q ^ 5) :=
  Upstream.modFiveProduct_eq_qPochhammer q 3

theorem quintupleProduct_mul_rrProducts
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q * Upstream.modFiveProduct q 2 *
        Upstream.modFiveProduct q 3 =
      qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq10 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hA := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 5) hq5
  have hB := qPochhammerInfinity_even_odd (q ^ 3) (q ^ 5) hq5
  have hsplit2 := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 10) hq10
  have hsplit8 := qPochhammerInfinity_even_odd (q ^ 8) (q ^ 10) hq10
  have hsplit4 := qPochhammerInfinity_even_odd (q ^ 4) (q ^ 10) hq10
  have hsplit6 := qPochhammerInfinity_even_odd (q ^ 6) (q ^ 10) hq10
  have hAparameter : q ^ 2 * q ^ 5 = q ^ 7 := by ring
  have hBparameter : q ^ 3 * q ^ 5 = q ^ 8 := by ring
  have hsplit2parameter : q ^ 2 * q ^ 10 = q ^ 12 := by ring
  have hsplit8parameter : q ^ 8 * q ^ 10 = q ^ 18 := by ring
  have hsplit4parameter : q ^ 4 * q ^ 10 = q ^ 14 := by ring
  have hsplit6parameter : q ^ 6 * q ^ 10 = q ^ 16 := by ring
  have hbase10 : (q ^ 5) ^ 2 = q ^ 10 := by ring
  have hbase20 : (q ^ 10) ^ 2 = q ^ 20 := by ring
  rw [hAparameter, hbase10] at hA
  rw [hBparameter, hbase10] at hB
  rw [hsplit2parameter, hbase20] at hsplit2
  rw [hsplit8parameter, hbase20] at hsplit8
  rw [hsplit4parameter, hbase20] at hsplit4
  rw [hsplit6parameter, hbase20] at hsplit6
  have hsign3 := qPochhammerInfinity_mul_neg (q ^ 3) (q ^ 10) hq10
  have hsign7 := qPochhammerInfinity_mul_neg (q ^ 7) (q ^ 10) hq10
  have hsign3' :
      qPochhammerInfinity (q ^ 3) (q ^ 10) *
          qPochhammerInfinity (-(q ^ 3)) (q ^ 10) =
        qPochhammerInfinity (q ^ 6) (q ^ 20) := by
    simpa [hbase20, show (q ^ 3) ^ 2 = q ^ 6 by ring] using hsign3
  have hsign7' :
      qPochhammerInfinity (q ^ 7) (q ^ 10) *
          qPochhammerInfinity (-(q ^ 7)) (q ^ 10) =
        qPochhammerInfinity (q ^ 14) (q ^ 20) := by
    simpa [hbase20, show (q ^ 7) ^ 2 = q ^ 14 by ring] using hsign7
  rw [quintupleProduct_formula q hq hq0,
    modFiveProduct_two_formula, modFiveProduct_three_formula, hA, hB]
  calc
    qPochhammerInfinity (q ^ 10) (q ^ 10) *
              qPochhammerInfinity (-(q ^ 7)) (q ^ 10) *
              qPochhammerInfinity (-(q ^ 3)) (q ^ 10) *
              qPochhammerInfinity (q ^ 4) (q ^ 20) *
              qPochhammerInfinity (q ^ 16) (q ^ 20) *
            (qPochhammerInfinity (q ^ 2) (q ^ 10) *
              qPochhammerInfinity (q ^ 7) (q ^ 10)) *
          (qPochhammerInfinity (q ^ 3) (q ^ 10) *
            qPochhammerInfinity (q ^ 8) (q ^ 10)) =
        (qPochhammerInfinity (q ^ 3) (q ^ 10) *
            qPochhammerInfinity (-(q ^ 3)) (q ^ 10)) *
          (qPochhammerInfinity (q ^ 7) (q ^ 10) *
            qPochhammerInfinity (-(q ^ 7)) (q ^ 10)) *
          qPochhammerInfinity (q ^ 2) (q ^ 10) *
          qPochhammerInfinity (q ^ 4) (q ^ 20) *
          qPochhammerInfinity (q ^ 16) (q ^ 20) *
          qPochhammerInfinity (q ^ 8) (q ^ 10) *
          qPochhammerInfinity (q ^ 10) (q ^ 10) := by ring
    _ = qPochhammerInfinity (q ^ 6) (q ^ 20) *
          qPochhammerInfinity (q ^ 14) (q ^ 20) *
          qPochhammerInfinity (q ^ 2) (q ^ 10) *
          qPochhammerInfinity (q ^ 4) (q ^ 20) *
          qPochhammerInfinity (q ^ 16) (q ^ 20) *
          qPochhammerInfinity (q ^ 8) (q ^ 10) *
          qPochhammerInfinity (q ^ 10) (q ^ 10) := by
            rw [hsign3', hsign7']
    _ = qPochhammerInfinity (q ^ 2) (q ^ 10) *
          (qPochhammerInfinity (q ^ 4) (q ^ 20) *
            qPochhammerInfinity (q ^ 14) (q ^ 20)) *
          (qPochhammerInfinity (q ^ 6) (q ^ 20) *
            qPochhammerInfinity (q ^ 16) (q ^ 20)) *
          qPochhammerInfinity (q ^ 8) (q ^ 10) *
          qPochhammerInfinity (q ^ 10) (q ^ 10) := by ring
    _ = qPochhammerInfinity (q ^ 2) (q ^ 10) *
          qPochhammerInfinity (q ^ 4) (q ^ 10) *
          qPochhammerInfinity (q ^ 6) (q ^ 10) *
          qPochhammerInfinity (q ^ 8) (q ^ 10) *
          qPochhammerInfinity (q ^ 10) (q ^ 10) := by
            rw [← hsplit4, ← hsplit6]
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) :=
      (Entry_3_5_1.evenEulerProduct_modTen q hq).symm

/-! ## Source derivation and endpoint -/

/-- The two source ingredients and their exact product normalization. -/
theorem sourceSpecializations
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    leftSeries q = Upstream.rogersRamanujanSecondSeries q ∧
    rightSeries q =
      Upstream.quintupleTheoremSeries (q ^ 10) (-(q ^ 3)⁻¹) ∧
    quintupleProduct q * Upstream.modFiveProduct q 2 *
        Upstream.modFiveProduct q 3 =
      qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  exact ⟨leftSeries_eq_rogersRamanujan q,
    rightSeries_eq_quintupleSeries q hq hq0,
    quintupleProduct_mul_rrProducts q hq hq0⟩

theorem statement_of_nonzero
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    statement q := by
  have hq10 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hquintuple :=
    Upstream.quintupleTheorem_identity
      (q ^ 10) (-(q ^ 3)⁻¹) hq10 (pow_ne_zero 10 hq0)
      (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 3 hq0)))
  have hrr := Upstream.rogersRamanujan_second q hq hq0
  have hproduct := quintupleProduct_mul_rrProducts q hq hq0
  rw [statement, leftSeries_eq_rogersRamanujan,
    rightSeries_eq_quintupleSeries q hq hq0]
  calc
    qPochhammerInfinity (q ^ 2) (q ^ 2) *
          Upstream.rogersRamanujanSecondSeries q =
        (quintupleProduct q * Upstream.modFiveProduct q 2 *
            Upstream.modFiveProduct q 3) *
          Upstream.rogersRamanujanSecondSeries q := by rw [hproduct]
    _ = quintupleProduct q *
          (Upstream.rogersRamanujanSecondSeries q *
            Upstream.modFiveProduct q 2 *
              Upstream.modFiveProduct q 3) := by ring
    _ = quintupleProduct q := by rw [hrr, mul_one]
    _ = Upstream.quintupleTheoremSeries (q ^ 10) (-(q ^ 3)⁻¹) :=
      hquintuple

theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [Upstream.finiteQPochhammer]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hexp : n ^ 2 + n ≠ 0 := by nlinarith
    rw [zero_pow hexp, zero_div]

theorem rightSeries_zero : rightSeries 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · norm_num [rightTerm, firstExponent, secondExponent]
  · intro n hn
    have hfirst : firstExponent n ≠ 0 :=
      ne_of_gt (firstExponent_pos_of_ne_zero n hn)
    have hsecond : secondExponent n ≠ 0 :=
      ne_of_gt (secondExponent_pos n)
    rw [rightTerm, zero_zpow _ hfirst, zero_zpow _ hsecond]
    ring

theorem statement_zero : statement 0 := by
  rw [statement, leftSeries_zero, rightSeries_zero]
  simp [qPochhammerInfinity, qPochhammerFactor]

/-- Entry 3.5.2 on the full chapter disk, including `q=0`. -/
theorem statement_of_chapterDomain
    (q : ℂ) (hq : chapterDomain q) :
    statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact statement_zero
  · exact statement_of_nonzero q hq hq0

end RNotes.PartII.Chapter03.Entry_3_5_2


