-- Prove2me | Definitions.hex_2c.hex_48.Def_RNotes_PartII_Chapter03_Entry_3_5_1
-- name    : RNotes_PartII_Chapter03_Entry_3_5_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:17:22.999562+00:00
-- url     : https://prove2.me/theorems/2c487551-afd9-585a-8f5b-49448a03223d
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_5_1
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_5_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 34 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_5_1 of the rnote repository at 10f18208.

import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.5.1

Entry 3.5.1 (p. 48), equation (3.5.1), is

```text
  (q^2;q^2)_infinity * sum n >= 0, q^(n^2)/(q;q)_n
    = sum n in Z, (-1)^n q^(15*n^2+2*n) (1+q^(6*n+1)).
```

The source applies the first Rogers--Ramanujan identity and then the
quintuple product identity at base `q^10` with parameter `-q^(-1)`.  The
right summand is expanded into its two nonnegative total exponents; this
keeps the endpoint `q=0` literal despite the factored display's negative
inner powers for negative `n`.
-/

namespace RNotes.PartII.Chapter03.Entry_3_5_1

open RNotes

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / Upstream.finiteQPochhammer q n

/-- First total exponent in the expanded source summand. -/
def firstExponent (n : ℤ) : ℤ :=
  15 * n ^ 2 + 2 * n

/-- Second total exponent after distributing `1+q^(6*n+1)`. -/
def secondExponent (n : ℤ) : ℤ :=
  15 * n ^ 2 + 8 * n + 1

theorem firstExponent_nonneg (n : ℤ) : 0 ≤ firstExponent n := by
  rw [firstExponent, show 15 * n ^ 2 + 2 * n = n * (15 * n + 2) by ring]
  by_cases hn : 0 ≤ n
  · exact mul_nonneg hn (by nlinarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)

theorem secondExponent_pos (n : ℤ) : 0 < secondExponent n := by
  rw [secondExponent,
    show 15 * n ^ 2 + 8 * n + 1 = n * (15 * n + 8) + 1 by ring]
  by_cases hn : 0 ≤ n
  · nlinarith [mul_nonneg hn (by nlinarith : 0 ≤ 15 * n + 8)]
  · have hn' : n ≤ -1 := by omega
    have hn0 : n ≤ 0 := (lt_of_not_ge hn).le
    have hlinear : 15 * n + 8 ≤ 0 := by nlinarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn0 hlinear]

/-- The printed bilateral summand, expanded into its two total powers. -/
noncomputable def rightTerm (q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n *
    (q ^ firstExponent n + q ^ secondExponent n)

noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℤ, rightTerm q n

noncomputable def statement (q : ℂ) : Prop :=
  qPochhammerInfinity (q ^ 2) (q ^ 2) * leftSeries q =
    rightSeries q

/-! ## Exact Rogers--Ramanujan sum bridge -/

theorem leftSeries_eq_rogersRamanujan (q : ℂ) :
    leftSeries q = Upstream.rogersRamanujanFirstSeries q := by
  rw [leftSeries, Upstream.rogersRamanujanFirstSeries_eq_tsum]
  apply tsum_congr
  intro n
  simp only [pow_two]

/-! ## Quintuple-series substitution -/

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
    convert Int.two_dvd_mul_add_one (n - 1) using 1
    ring
  exact Int.ediv_mul_cancel hdiv

private theorem thetaInteger_sum (n : ℤ) :
    thetaForwardInteger n + thetaBackwardInteger n = n ^ 2 := by
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n]

private theorem thetaInteger_first_weight (n : ℤ) :
    17 * thetaForwardInteger n + 13 * thetaBackwardInteger n =
      firstExponent n := by
  rw [firstExponent]
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n]

private theorem thetaInteger_second_weight (n : ℤ) :
    23 * thetaForwardInteger n + 7 * thetaBackwardInteger n + 1 =
      secondExponent n := by
  rw [secondExponent]
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n]

private theorem negOneZpow_sq (n : ℤ) :
    (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : Even n := ⟨k, hk⟩
    have hsq : Even (n ^ 2) := ⟨2 * k ^ 2, by rw [hk]; ring⟩
    simp [neg_one_zpow_eq_ite, hn, hsq]
  · have hn : ¬Even n := by
      rintro ⟨j, hj⟩
      rw [hk] at hj
      omega
    have hsq : ¬Even (n ^ 2) := by
      rintro ⟨j, hj⟩
      rw [hk] at hj
      ring_nf at hj
      omega
    simp [neg_one_zpow_eq_ite, hn, hsq]

/-- A reusable monomial formula for the signed theta factors in Section 3.5. -/
theorem ramanujanThetaTerm_neg_powers
    (q : ℂ) (hq0 : q ≠ 0) (r s : ℕ) (n : ℤ) :
    ramanujanThetaTerm (-(q ^ r)) (-(q ^ s)) n =
      (-1 : ℂ) ^ n *
        q ^ ((r : ℤ) * thetaForwardInteger n +
          (s : ℤ) * thetaBackwardInteger n) := by
  have hminus : (-1 : ℂ) ≠ 0 := by norm_num
  rw [ramanujanThetaTerm]
  rw [← zpow_natCast, thetaForwardExponent_cast,
    ← zpow_natCast (-(q ^ s)) (thetaBackwardExponent n),
    thetaBackwardExponent_cast]
  rw [show (-(q ^ r) : ℂ) = (-1 : ℂ) * q ^ r by ring,
    show (-(q ^ s) : ℂ) = (-1 : ℂ) * q ^ s by ring]
  simp only [mul_zpow]
  have hqr :
      (q ^ r : ℂ) ^ thetaForwardInteger n =
        q ^ ((r : ℤ) * thetaForwardInteger n) := by
    simpa using
      (zpow_mul q (r : ℤ) (thetaForwardInteger n)).symm
  have hqs :
      (q ^ s : ℂ) ^ thetaBackwardInteger n =
        q ^ ((s : ℤ) * thetaBackwardInteger n) := by
    simpa using
      (zpow_mul q (s : ℤ) (thetaBackwardInteger n)).symm
  rw [hqr, hqs]
  rw [show
      (-1 : ℂ) ^ thetaForwardInteger n *
            q ^ ((r : ℤ) * thetaForwardInteger n) *
          ((-1 : ℂ) ^ thetaBackwardInteger n *
            q ^ ((s : ℤ) * thetaBackwardInteger n)) =
        ((-1 : ℂ) ^ thetaForwardInteger n *
          (-1 : ℂ) ^ thetaBackwardInteger n) *
        (q ^ ((r : ℤ) * thetaForwardInteger n) *
          q ^ ((s : ℤ) * thetaBackwardInteger n)) by ring]
  rw [← zpow_add₀ hminus, ← zpow_add₀ hq0,
    thetaInteger_sum, negOneZpow_sq]

private theorem firstThetaTerm_eq
    (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    ramanujanThetaTerm (-(q ^ 17)) (-(q ^ 13)) n =
      (-1 : ℂ) ^ n * q ^ firstExponent n := by
  have hminus : (-1 : ℂ) ≠ 0 := by norm_num
  rw [ramanujanThetaTerm]
  rw [← zpow_natCast, thetaForwardExponent_cast,
    ← zpow_natCast (-(q ^ 13)) (thetaBackwardExponent n),
    thetaBackwardExponent_cast]
  rw [show (-(q ^ 17) : ℂ) = (-1 : ℂ) * q ^ 17 by ring,
    show (-(q ^ 13) : ℂ) = (-1 : ℂ) * q ^ 13 by ring]
  simp only [mul_zpow]
  have hq17 :
      (q ^ 17 : ℂ) ^ thetaForwardInteger n =
        q ^ (17 * thetaForwardInteger n) := by
    simpa using
      (zpow_mul q (17 : ℤ) (thetaForwardInteger n)).symm
  have hq13 :
      (q ^ 13 : ℂ) ^ thetaBackwardInteger n =
        q ^ (13 * thetaBackwardInteger n) := by
    simpa using
      (zpow_mul q (13 : ℤ) (thetaBackwardInteger n)).symm
  rw [hq17, hq13]
  rw [show
      (-1 : ℂ) ^ thetaForwardInteger n *
            q ^ (17 * thetaForwardInteger n) *
          ((-1 : ℂ) ^ thetaBackwardInteger n *
            q ^ (13 * thetaBackwardInteger n)) =
        ((-1 : ℂ) ^ thetaForwardInteger n *
          (-1 : ℂ) ^ thetaBackwardInteger n) *
        (q ^ (17 * thetaForwardInteger n) *
          q ^ (13 * thetaBackwardInteger n)) by ring]
  rw [← zpow_add₀ hminus, ← zpow_add₀ hq0,
    thetaInteger_sum, thetaInteger_first_weight, negOneZpow_sq]

private theorem secondThetaTerm_eq
    (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    q * ramanujanThetaTerm (-(q ^ 7)) (-(q ^ 23)) (-n) =
      (-1 : ℂ) ^ n * q ^ secondExponent n := by
  have hminus : (-1 : ℂ) ≠ 0 := by norm_num
  rw [ramanujanThetaTerm_swap_neg, ramanujanThetaTerm]
  rw [← zpow_natCast, thetaForwardExponent_cast,
    ← zpow_natCast (-(q ^ 7)) (thetaBackwardExponent n),
    thetaBackwardExponent_cast]
  rw [show (-(q ^ 23) : ℂ) = (-1 : ℂ) * q ^ 23 by ring,
    show (-(q ^ 7) : ℂ) = (-1 : ℂ) * q ^ 7 by ring]
  simp only [mul_zpow]
  have hq23 :
      (q ^ 23 : ℂ) ^ thetaForwardInteger n =
        q ^ (23 * thetaForwardInteger n) := by
    simpa using
      (zpow_mul q (23 : ℤ) (thetaForwardInteger n)).symm
  have hq7 :
      (q ^ 7 : ℂ) ^ thetaBackwardInteger n =
        q ^ (7 * thetaBackwardInteger n) := by
    simpa using
      (zpow_mul q (7 : ℤ) (thetaBackwardInteger n)).symm
  rw [hq23, hq7]
  rw [show
      q * (((-1 : ℂ) ^ thetaForwardInteger n *
            q ^ (23 * thetaForwardInteger n)) *
          ((-1 : ℂ) ^ thetaBackwardInteger n *
            q ^ (7 * thetaBackwardInteger n))) =
        ((-1 : ℂ) ^ thetaForwardInteger n *
          (-1 : ℂ) ^ thetaBackwardInteger n) *
        (q ^ (23 * thetaForwardInteger n) *
          q ^ (7 * thetaBackwardInteger n) * q) by ring]
  nth_rewrite 3 [show (q : ℂ) = q ^ (1 : ℤ) by simp]
  rw [← zpow_add₀ hminus, ← zpow_add₀ hq0,
    ← zpow_add₀ hq0, thetaInteger_sum]
  rw [show
      23 * thetaForwardInteger n + 7 * thetaBackwardInteger n + 1 =
        secondExponent n by exact thetaInteger_second_weight n]
  rw [negOneZpow_sq]

theorem rightTerm_eq_quintupleTerm
    (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    rightTerm q n =
      Upstream.quintupleTheoremSeriesTerm (q ^ 10) (-q⁻¹) n := by
  have hsub :=
    RNotes.PartI.Chapter01.Entry_1_2_1.quintupleTheoremSeriesTerm_substitution
      (q ^ 7) q (pow_ne_zero 7 hq0) hq0 n
  have hbase : q ^ 7 * q ^ 3 = q ^ 10 := by ring
  have hfirstA : -((q ^ 7) ^ 2 * q ^ 3) = -(q ^ 17) := by ring
  have hfirstB : -(q ^ 7 * q ^ 6) = -(q ^ 13) := by ring
  have hsecondB : -((q ^ 7) ^ 2 * q ^ 9) = -(q ^ 23) := by ring
  rw [hbase, hfirstA, hfirstB, hsecondB] at hsub
  rw [firstThetaTerm_eq q hq0 n,
    secondThetaTerm_eq q hq0 n] at hsub
  rw [rightTerm, hsub]
  ring

theorem rightSeries_eq_quintupleSeries
    (q : ℂ) (hq0 : q ≠ 0) :
    rightSeries q =
      Upstream.quintupleTheoremSeries (q ^ 10) (-q⁻¹) := by
  rw [rightSeries, Upstream.quintupleTheoremSeries_eq_tsum]
  exact tsum_congr fun n => rightTerm_eq_quintupleTerm q hq0 n

/-! ## Product normalization -/

noncomputable def quintupleProduct (q : ℂ) : ℂ :=
  Upstream.quintupleTheoremProduct (q ^ 10) (-q⁻¹)

theorem quintupleProduct_formula
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q =
      qPochhammerInfinity (q ^ 10) (q ^ 10) *
        qPochhammerInfinity (-(q ^ 9)) (q ^ 10) *
        qPochhammerInfinity (-q) (q ^ 10) *
        qPochhammerInfinity (q ^ 8) (q ^ 20) *
        qPochhammerInfinity (q ^ 12) (q ^ 20) := by
  have hq10 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hproduct :=
    Upstream.quintupleTheoremProduct_eq_qPochhammer
      (q ^ 10) (-q⁻¹) hq10
  have hzq : (-q⁻¹) * q ^ 10 = -(q ^ 9) := by
    field_simp [hq0]
  have hzinv : (-q⁻¹ : ℂ)⁻¹ = -q := by
    field_simp [hq0]
  have hzsq : (-q⁻¹) ^ 2 * q ^ 10 = q ^ 8 := by
    field_simp [hq0]
  have hzinvsq : (-q⁻¹ : ℂ)⁻¹ ^ 2 * q ^ 10 = q ^ 12 := by
    field_simp [hq0]
  have hbase : (q ^ 10) ^ 2 = q ^ 20 := by ring
  rw [quintupleProduct]
  rw [hproduct, hzq, hzsq, hzinvsq, hzinv, hbase]

theorem modFiveProduct_one_formula (q : ℂ) :
    Upstream.modFiveProduct q 1 =
      qPochhammerInfinity q (q ^ 5) := by
  rw [Upstream.modFiveProduct_eq_qPochhammer]
  simp

theorem modFiveProduct_four_formula (q : ℂ) :
    Upstream.modFiveProduct q 4 =
      qPochhammerInfinity (q ^ 4) (q ^ 5) :=
  Upstream.modFiveProduct_eq_qPochhammer q 4

theorem evenEulerProduct_modTen
    (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) =
      qPochhammerInfinity (q ^ 2) (q ^ 10) *
        qPochhammerInfinity (q ^ 4) (q ^ 10) *
        qPochhammerInfinity (q ^ 6) (q ^ 10) *
        qPochhammerInfinity (q ^ 8) (q ^ 10) *
        qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [Upstream.qPochhammerInfinity_self_eq_modFiveProducts (q ^ 2) hq2]
  rw [Upstream.modFiveProduct_eq_qPochhammer,
    Upstream.modFiveProduct_eq_qPochhammer,
    Upstream.modFiveProduct_eq_qPochhammer,
    Upstream.modFiveProduct_eq_qPochhammer,
    Upstream.modFiveProduct_eq_qPochhammer]
  congr 1 <;> ring_nf

theorem quintupleProduct_mul_rrProducts
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q * Upstream.modFiveProduct q 1 *
        Upstream.modFiveProduct q 4 =
      qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq10 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hA := qPochhammerInfinity_even_odd q (q ^ 5) hq5
  have hB := qPochhammerInfinity_even_odd (q ^ 4) (q ^ 5) hq5
  have hsplit2 := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 10) hq10
  have hsplit8 := qPochhammerInfinity_even_odd (q ^ 8) (q ^ 10) hq10
  have hAparameter : q * q ^ 5 = q ^ 6 := by ring
  have hBparameter : q ^ 4 * q ^ 5 = q ^ 9 := by ring
  have hsplit2parameter : q ^ 2 * q ^ 10 = q ^ 12 := by ring
  have hsplit8parameter : q ^ 8 * q ^ 10 = q ^ 18 := by ring
  have hbase10 : (q ^ 5) ^ 2 = q ^ 10 := by ring
  have hbase20 : (q ^ 10) ^ 2 = q ^ 20 := by ring
  rw [hAparameter, hbase10] at hA
  rw [hBparameter, hbase10] at hB
  rw [hsplit2parameter, hbase20] at hsplit2
  rw [hsplit8parameter, hbase20] at hsplit8
  have hsign1 := qPochhammerInfinity_mul_neg q (q ^ 10) hq10
  have hsign9 := qPochhammerInfinity_mul_neg (q ^ 9) (q ^ 10) hq10
  have hsign1' :
      qPochhammerInfinity q (q ^ 10) *
          qPochhammerInfinity (-q) (q ^ 10) =
        qPochhammerInfinity (q ^ 2) (q ^ 20) := by
    simpa [hbase20] using hsign1
  have hsign9' :
      qPochhammerInfinity (q ^ 9) (q ^ 10) *
          qPochhammerInfinity (-(q ^ 9)) (q ^ 10) =
        qPochhammerInfinity (q ^ 18) (q ^ 20) := by
    simpa [hbase20, show (q ^ 9) ^ 2 = q ^ 18 by ring] using hsign9
  rw [quintupleProduct_formula q hq hq0,
    modFiveProduct_one_formula, modFiveProduct_four_formula, hA, hB]
  calc
    qPochhammerInfinity (q ^ 10) (q ^ 10) *
              qPochhammerInfinity (-(q ^ 9)) (q ^ 10) *
              qPochhammerInfinity (-q) (q ^ 10) *
              qPochhammerInfinity (q ^ 8) (q ^ 20) *
              qPochhammerInfinity (q ^ 12) (q ^ 20) *
            (qPochhammerInfinity q (q ^ 10) *
              qPochhammerInfinity (q ^ 6) (q ^ 10)) *
          (qPochhammerInfinity (q ^ 4) (q ^ 10) *
            qPochhammerInfinity (q ^ 9) (q ^ 10)) =
        (qPochhammerInfinity q (q ^ 10) *
            qPochhammerInfinity (-q) (q ^ 10)) *
          (qPochhammerInfinity (q ^ 9) (q ^ 10) *
            qPochhammerInfinity (-(q ^ 9)) (q ^ 10)) *
          qPochhammerInfinity (q ^ 12) (q ^ 20) *
          qPochhammerInfinity (q ^ 8) (q ^ 20) *
          qPochhammerInfinity (q ^ 6) (q ^ 10) *
          qPochhammerInfinity (q ^ 4) (q ^ 10) *
          qPochhammerInfinity (q ^ 10) (q ^ 10) := by ring
    _ = qPochhammerInfinity (q ^ 2) (q ^ 20) *
          qPochhammerInfinity (q ^ 18) (q ^ 20) *
          qPochhammerInfinity (q ^ 12) (q ^ 20) *
          qPochhammerInfinity (q ^ 8) (q ^ 20) *
          qPochhammerInfinity (q ^ 6) (q ^ 10) *
          qPochhammerInfinity (q ^ 4) (q ^ 10) *
          qPochhammerInfinity (q ^ 10) (q ^ 10) := by
            rw [hsign1', hsign9']
    _ = (qPochhammerInfinity (q ^ 2) (q ^ 20) *
            qPochhammerInfinity (q ^ 12) (q ^ 20)) *
          qPochhammerInfinity (q ^ 4) (q ^ 10) *
          qPochhammerInfinity (q ^ 6) (q ^ 10) *
          (qPochhammerInfinity (q ^ 8) (q ^ 20) *
            qPochhammerInfinity (q ^ 18) (q ^ 20)) *
          qPochhammerInfinity (q ^ 10) (q ^ 10) := by ring
    _ = qPochhammerInfinity (q ^ 2) (q ^ 10) *
          qPochhammerInfinity (q ^ 4) (q ^ 10) *
          qPochhammerInfinity (q ^ 6) (q ^ 10) *
          qPochhammerInfinity (q ^ 8) (q ^ 10) *
          qPochhammerInfinity (q ^ 10) (q ^ 10) := by
            rw [← hsplit2, ← hsplit8]
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) :=
      (evenEulerProduct_modTen q hq).symm

/-! ## Source derivation and endpoint -/

/-- The two source ingredients and their exact product normalization. -/
theorem sourceSpecializations
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    leftSeries q = Upstream.rogersRamanujanFirstSeries q ∧
    rightSeries q =
      Upstream.quintupleTheoremSeries (q ^ 10) (-q⁻¹) ∧
    quintupleProduct q * Upstream.modFiveProduct q 1 *
        Upstream.modFiveProduct q 4 =
      qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  exact ⟨leftSeries_eq_rogersRamanujan q,
    rightSeries_eq_quintupleSeries q hq0,
    quintupleProduct_mul_rrProducts q hq hq0⟩

theorem statement_of_nonzero
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    statement q := by
  have hq10 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hquintuple :=
    Upstream.quintupleTheorem_identity
      (q ^ 10) (-q⁻¹) hq10 (pow_ne_zero 10 hq0)
      (neg_ne_zero.mpr (inv_ne_zero hq0))
  have hrr := Upstream.rogersRamanujan_first q hq hq0
  have hproduct := quintupleProduct_mul_rrProducts q hq hq0
  rw [statement, leftSeries_eq_rogersRamanujan,
    rightSeries_eq_quintupleSeries q hq0]
  calc
    qPochhammerInfinity (q ^ 2) (q ^ 2) *
          Upstream.rogersRamanujanFirstSeries q =
        (quintupleProduct q * Upstream.modFiveProduct q 1 *
            Upstream.modFiveProduct q 4) *
          Upstream.rogersRamanujanFirstSeries q := by rw [hproduct]
    _ = quintupleProduct q *
          (Upstream.rogersRamanujanFirstSeries q *
            Upstream.modFiveProduct q 1 *
              Upstream.modFiveProduct q 4) := by ring
    _ = quintupleProduct q := by rw [hrr, mul_one]
    _ = Upstream.quintupleTheoremSeries (q ^ 10) (-q⁻¹) := hquintuple

theorem firstExponent_pos_of_ne_zero
    (n : ℤ) (hn0 : n ≠ 0) : 0 < firstExponent n := by
  rw [firstExponent, show 15 * n ^ 2 + 2 * n = n * (15 * n + 2) by ring]
  by_cases hn : 0 < n
  · exact mul_pos hn (by nlinarith)
  · have hnneg : n < 0 := lt_of_le_of_ne (by omega) hn0
    exact mul_pos_of_neg_of_neg hnneg (by nlinarith)

theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [Upstream.finiteQPochhammer]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hsq : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    rw [zero_pow hsq, zero_div]

theorem rightSeries_zero : rightSeries 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm, firstExponent, secondExponent]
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

/-- Entry 3.5.1 on the full chapter disk, including `q=0`. -/
theorem statement_of_chapterDomain
    (q : ℂ) (hq : chapterDomain q) :
    statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact statement_zero
  · exact statement_of_nonzero q hq hq0

end RNotes.PartII.Chapter03.Entry_3_5_1


