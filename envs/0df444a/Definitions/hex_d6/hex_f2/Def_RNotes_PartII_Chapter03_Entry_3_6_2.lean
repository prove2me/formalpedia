-- Prove2me | Definitions.hex_d6.hex_f2.Def_RNotes_PartII_Chapter03_Entry_3_6_2
-- name    : RNotes_PartII_Chapter03_Entry_3_6_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:19:56.894416+00:00
-- url     : https://prove2.me/theorems/d6f2d3ab-fdfc-5552-b891-96cef3195a03
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_2
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 62 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_2 of the rnote repository at 10f18208.

import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
import Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3
import Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6
import Definitions.hex_c7.hex_2b.Def_RNotes_PartII_Chapter03_Entry_3_4_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.6.2

Andrews--Berndt, Part II, Entry 3.6.2, printed pages 75--76, records

    (q^4;q^4)_infinity * sum_{n>=0} q^(n(n+1)/2)/(q^2;q^2)_n
      = sum_{n>=0} (-q;q^2)_n q^(n^2+n)
        + sum_{n>=1} q^(2n^2-n)/(-q;q^2)_n.

The source first combines the two sums on the right into a bilateral sum.
Euler's product expansion then turns its infinite-product normalization into
an absolutely convergent double series.  Splitting the Euler index into even
and odd parts and translating the integer theta index factors the double sum
into a Jacobi theta series times the source-left series.  Finally Jacobi's
triple product and an even--odd product splitting give the printed factor
`(q^4;q^4)_infinity`.

All rearrangements below are justified by absolute summability.  In
particular, no value is assigned to a divergent bilateral or double series.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_2

open RNotes
open scoped Topology

/-- The standing Chapter 3 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The triangular summand on the left of Entry 3.6.2. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The triangular series on the left of Entry 3.6.2. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The first summand on the right of Entry 3.6.2. -/
noncomputable def firstRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2 + n)

/-- The first series on the right of Entry 3.6.2. -/
noncomputable def firstRightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, firstRightTerm q n

/-- The second source sum, with its index shifted from `k >= 1` to `n >= 0`. -/
noncomputable def secondRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * (n + 1) ^ 2 - (n + 1)) /
    RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1)

/-- The shifted second series on the right of Entry 3.6.2. -/
noncomputable def secondRightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, secondRightTerm q n

/-- Entry 3.6.2 exactly as printed, with the second sum reindexed by one. -/
noncomputable def statement (q : ℂ) : Prop :=
  qPochhammerInfinity (q ^ 4) (q ^ 4) * leftSeries q =
    firstRightSeries q + secondRightSeries q

/-- Squaring a chapter parameter preserves the open-unit-disk condition. -/
theorem norm_q_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- The left source series is absolutely summable. -/
theorem leftTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  have hq2 := norm_q_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  have hmajor : Summable (fun n : ℕ => C * ‖q‖ ^ RNotesQseries.triangular n) :=
    by
      simpa [norm_pow] using
        (PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
          1 q (by norm_num) hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [leftTerm, div_eq_mul_inv, norm_mul, norm_pow]
  simpa [mul_comm] using
    (mul_le_mul_of_nonneg_left (hC n)
      (pow_nonneg (norm_nonneg q) (RNotesQseries.triangular n)))

/-- The first source power is a triangular power of `q^2`. -/
theorem firstPower_eq_triangular (q : ℂ) (n : ℕ) :
    q ^ (n ^ 2 + n) = (q ^ 2) ^ RNotesQseries.triangular n := by
  rw [← pow_mul]
  congr 1
  have htri := RNotesQseries.two_mul_triangular n
  nlinarith

/-- The first source series is absolutely summable. -/
theorem firstRightTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (firstRightTerm q) := by
  have hq2 := norm_q_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) (q ^ 2) hq2
  have hmajor : Summable
      (fun n : ℕ => C * ‖q ^ 2‖ ^ RNotesQseries.triangular n) := by
    simpa using
      (PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
        1 (q ^ 2) (by norm_num) hq2).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [firstRightTerm, norm_mul, firstPower_eq_triangular, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n)
    (pow_nonneg (norm_nonneg _) _)

/-- The positive bilateral power is the natural part of `f(q,q^3)`. -/
theorem positivePower_eq_thetaNatTerm (q : ℂ) (n : ℕ) :
    q ^ (2 * n ^ 2 - n) = thetaNatTerm q (q ^ 4) n := by
  unfold thetaNatTerm
  rw [← pow_mul, ← pow_add]
  have hchoose := PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  have hnle : n ≤ 2 * n ^ 2 := by nlinarith
  have hexp : 2 * n ^ 2 - n = n + 4 * Nat.choose n 2 := by omega
  congr 1

/-- The nonnegative half of the bilateral source series. -/
noncomputable def positiveBilateralTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n ^ 2 - n) /
    RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n

/-- The nonnegative bilateral half is absolutely summable. -/
theorem positiveBilateralTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (positiveBilateralTerm q) := by
  have hq2 := norm_q_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2)
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htheta : Summable (thetaNatTerm q (q ^ 4)) :=
    summable_thetaNatTerm q (q ^ 4) hq4
  have hmajor : Summable (fun n : ℕ => C * ‖thetaNatTerm q (q ^ 4) n‖) :=
    htheta.norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [positiveBilateralTerm, div_eq_mul_inv, norm_mul,
    positivePower_eq_thetaNatTerm]
  simpa [mul_comm] using
    (mul_le_mul_of_nonneg_left (hC n)
      (norm_nonneg (thetaNatTerm q (q ^ 4) n)))

/-- The second source series is absolutely summable. -/
theorem secondRightTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (secondRightTerm q) := by
  have htail : Summable (fun n : ℕ => positiveBilateralTerm q (n + 1)) := by
    apply (positiveBilateralTerm_summable q hq).comp_injective
    intro a b hab
    exact Nat.add_right_cancel hab
  apply htail.congr
  intro n
  rfl

/-- The bilateral source term, represented without negative finite indices. -/
noncomputable def bilateralSourceTerm (q : ℂ) : ℤ → ℂ :=
  Int.rec (positiveBilateralTerm q) (fun n => firstRightTerm q (n + 1))

/-- The two printed right-hand sums are one absolutely convergent bilateral sum. -/
theorem bilateralSource_sum (q : ℂ) (hq : chapterDomain q) :
    (∑' j : ℤ, bilateralSourceTerm q j) =
      firstRightSeries q + secondRightSeries q := by
  have hpos := positiveBilateralTerm_summable q hq
  have hfirst := firstRightTerm_summable q hq
  have hfirstTail : Summable (fun n : ℕ => firstRightTerm q (n + 1)) := by
    apply hfirst.comp_injective
    intro a b hab
    exact Nat.add_right_cancel hab
  have hposSplit := hpos.sum_add_tsum_nat_add 1
  have hfirstSplit := hfirst.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hposSplit hfirstSplit
  have hposZero : positiveBilateralTerm q 0 = 1 := by
    simp [positiveBilateralTerm, RNotes.Upstream.finiteQPoch]
  have hfirstZero : firstRightTerm q 0 = 1 := by
    simp [firstRightTerm, RNotes.Upstream.finiteQPoch]
  unfold bilateralSourceTerm
  rw [tsum_int_rec hpos hfirstTail]
  unfold firstRightSeries secondRightSeries
  rw [← hposSplit, ← hfirstSplit, hposZero, hfirstZero]
  simp only [secondRightTerm, positiveBilateralTerm]
  ring

/-! ## Infinite-product normalization of the bilateral sum -/

/-- The theta monomial which appears after Euler's expansion. -/
noncomputable def thetaCoreTerm (q : ℂ) (j : ℤ) : ℂ :=
  ramanujanThetaTerm q (q ^ 3) j

/-- On nonnegative integers the theta monomial is `q^(2n^2-n)`. -/
theorem thetaCoreTerm_natCast (q : ℂ) (n : ℕ) :
    thetaCoreTerm q (n : ℤ) = q ^ (2 * n ^ 2 - n) := by
  rw [thetaCoreTerm, ramanujanThetaTerm_natCast, thetaNatTerm]
  rw [show q * q ^ 3 = q ^ 4 by ring, ← pow_mul, ← pow_add]
  have hchoose := PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  congr 1
  omega

/-- At the negative index `-k`, the theta monomial is `q^(2k^2+k)`. -/
theorem thetaCoreTerm_neg_natCast (q : ℂ) (k : ℕ) :
    thetaCoreTerm q (-(k : ℤ)) = q ^ (2 * k ^ 2 + k) := by
  rw [thetaCoreTerm, ramanujanThetaTerm_neg_natCast, thetaNatTerm]
  rw [show q * q ^ 3 = q ^ 4 by ring, ← pow_mul, ← pow_mul, ← pow_add]
  have hchoose := PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  congr 1
  nlinarith

/-- The product tail multiplying one theta monomial after normalization. -/
noncomputable def shiftedTailTerm (q : ℂ) (j : ℤ) : ℂ :=
  thetaCoreTerm q j *
    qPochhammerInfinity (-q * (q ^ 2) ^ j) (q ^ 2)

/-- The normalized nonnegative bilateral coefficient is its shifted tail. -/
theorem normalized_bilateral_natCast (q : ℂ) (hq : chapterDomain q)
    (n : ℕ) :
    qPochhammerInfinity (-q) (q ^ 2) *
        bilateralSourceTerm q (n : ℤ) =
      shiftedTailTerm q (n : ℤ) := by
  have hq2 := norm_q_sq_lt_one q hq
  have hden :=
    PartII.Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2 n
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-q) (q ^ 2) hq2 n
  have hparam :
      -q * (q ^ 2) ^ n = -q * (q ^ 2) ^ (n : ℤ) := by simp
  rw [shiftedTailTerm, thetaCoreTerm_natCast]
  change qPochhammerInfinity (-q) (q ^ 2) *
      positiveBilateralTerm q n = _
  rw [positiveBilateralTerm, hsplit, hparam]
  field_simp [hden]

/-- Scalar cancellation in the reflected negative-index product. -/
theorem negativeReflectionScalar (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    q ^ k * (q ^ 2)⁻¹ ^ (k * (k + 1) / 2) *
        q ^ (2 * k ^ 2 + k) =
      q ^ (k ^ 2 + k) := by
  rw [inv_eq_one_div, div_pow, one_pow]
  field_simp [hq0]
  rw [show (q ^ 2) ^ (k * (k + 1) / 2) =
      q ^ (2 * (k * (k + 1) / 2)) by rw [pow_mul]]
  rw [← pow_add, ← pow_add]
  congr 1
  have htri := RNotesQseries.two_mul_triangular k
  rw [RNotesQseries.triangular] at htri
  have hprod : k * (k + 1) = k ^ 2 + k := by ring
  omega

/-- The normalized negative bilateral coefficient is also its shifted tail. -/
theorem normalized_bilateral_negSucc (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (n : ℕ) :
    qPochhammerInfinity (-q) (q ^ 2) *
        bilateralSourceTerm q (Int.negSucc n) =
      shiftedTailTerm q (Int.negSucc n) := by
  let k := n + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hq2 := norm_q_sq_lt_one q hq
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hj : Int.negSucc n = -(k : ℤ) := by dsimp [k]; omega
  have hparam :
      -q * (q ^ 2) ^ (-(k : ℤ)) =
        (-q) * (q ^ 2)⁻¹ ^ k := by
    simp [zpow_neg, zpow_natCast, inv_pow]
  have htailParam :
      ((-q) * (q ^ 2)⁻¹ ^ k) * (q ^ 2) ^ k = -q := by
    rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hQ0)]
    ring
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    ((-q) * (q ^ 2)⁻¹ ^ k) (q ^ 2) hq2 k
  have hreverse := Entry_3_4_1.finiteQPoch_reverse
    (-q) (q ^ 2) (neg_ne_zero.mpr hq0) hQ0 k
  have hquot : (q ^ 2) / (-q) = -q := by
    field_simp [hq0]
  rw [shiftedTailTerm, hj, thetaCoreTerm_neg_natCast]
  change qPochhammerInfinity (-q) (q ^ 2) *
      firstRightTerm q k = _
  rw [firstRightTerm]
  rw [hparam, hsplit, htailParam, hreverse, hquot]
  rw [show -(-q) = q by ring]
  rw [← negativeReflectionScalar q hq0 k]
  ring

/-- Multiplying the bilateral sum by its normalizing product gives the sum
of shifted Euler tails. -/
theorem normalized_bilateral_sum (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    qPochhammerInfinity (-q) (q ^ 2) *
        (∑' j : ℤ, bilateralSourceTerm q j) =
      ∑' j : ℤ, shiftedTailTerm q j := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  cases j with
  | ofNat n => exact normalized_bilateral_natCast q hq n
  | negSucc n => exact normalized_bilateral_negSucc q hq hq0 n

/-! ## Euler expansion and the parity reindexing -/

private theorem two_mul_thetaForwardInteger (j : ℤ) :
    2 * thetaForwardInteger j = j * (j + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one j)

private theorem two_mul_thetaBackwardInteger (j : ℤ) :
    2 * thetaBackwardInteger j = j * (j - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ j * (j - 1) := by
    convert Int.two_dvd_mul_add_one (j - 1) using 1 <;> (try rfl)
    ring
  exact Int.ediv_mul_cancel hdiv

private theorem thetaCoreIntegerWeight (j : ℤ) :
    thetaForwardInteger j + 3 * thetaBackwardInteger j =
      2 * j ^ 2 - j := by
  nlinarith [two_mul_thetaForwardInteger j,
    two_mul_thetaBackwardInteger j]

/-- Closed integer-power form of the theta monomial. -/
theorem thetaCoreTerm_eq_zpow (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) :
    thetaCoreTerm q j = q ^ (2 * j ^ 2 - j) := by
  rw [thetaCoreTerm, ramanujanThetaTerm]
  rw [← zpow_natCast q (thetaForwardExponent j), thetaForwardExponent_cast,
    ← zpow_natCast (q ^ 3) (thetaBackwardExponent j),
    thetaBackwardExponent_cast]
  have hforward :
      (q ^ 3 : ℂ) ^ thetaBackwardInteger j =
        q ^ (3 * thetaBackwardInteger j) := by
    simpa using (zpow_mul q (3 : ℤ) (thetaBackwardInteger j)).symm
  rw [hforward, ← zpow_add₀ hq0, thetaCoreIntegerWeight]

/-- One term of the Euler-expanded normalized bilateral series. -/
noncomputable def rawDoubleTerm (q : ℂ) (p : ℤ × ℕ) : ℂ :=
  thetaCoreTerm q p.1 *
    PartII.Chapter01.Entry_1_4_6.eulerParameterTerm
      (q ^ 2) (q⁻¹ * (q ^ 2) ^ p.1) p.2

/-- The separated even Euler branch, in translated theta coordinates. -/
noncomputable def evenKernel (q : ℂ) (p : ℤ × ℕ) : ℂ :=
  thetaCoreTerm q p.1 * leftTerm q (2 * p.2)

/-- The separated odd Euler branch, in reflected theta coordinates. -/
noncomputable def oddKernel (q : ℂ) (p : ℤ × ℕ) : ℂ :=
  thetaCoreTerm q p.1 * leftTerm q (2 * p.2 + 1)

/-- Translation of the theta coordinate in the even Euler branch. -/
def evenIndexEquiv : ℤ × ℕ ≃ ℤ × ℕ where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv := by rintro ⟨j, r⟩; ext <;> simp
  right_inv := by rintro ⟨j, r⟩; ext <;> simp

/-- Reflection of the theta coordinate in the odd Euler branch. -/
def oddIndexEquiv : ℤ × ℕ ≃ ℤ × ℕ where
  toFun p := (-p.1 - p.2, p.2)
  invFun p := (-p.1 - p.2, p.2)
  left_inv := by
    rintro ⟨j, r⟩
    apply Prod.ext
    · dsimp
      ring
    · rfl
  right_inv := by
    rintro ⟨j, r⟩
    apply Prod.ext
    · dsimp
      ring
    · rfl

private theorem eulerCrossPower (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) (m : ℕ) :
    (q⁻¹ * (q ^ 2) ^ j) ^ m = q ^ (-(m : ℤ) + 2 * j * m) := by
  have hinv : q⁻¹ ^ m = q ^ (-(m : ℤ)) := by
    simp [zpow_neg, zpow_natCast, inv_pow]
  have hbase : ((q ^ 2) ^ j) ^ m = q ^ (2 * j * m) := by
    calc
      ((q ^ 2) ^ j) ^ m = (q ^ 2) ^ (j * (m : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]
      _ = q ^ ((2 : ℤ) * (j * (m : ℤ))) := by
        simpa [zpow_natCast] using
          (zpow_mul q (2 : ℤ) (j * (m : ℤ))).symm
      _ = q ^ (2 * j * m) := by
        congr 1
        ring
  calc
    (q⁻¹ * (q ^ 2) ^ j) ^ m = q⁻¹ ^ m * ((q ^ 2) ^ j) ^ m := mul_pow _ _ _
    _ = q ^ (-(m : ℤ)) * q ^ (2 * j * m) := by rw [hinv, hbase]
    _ = q ^ (-(m : ℤ) + 2 * j * m) := (zpow_add₀ hq0 _ _).symm

private theorem eulerTriangularPower (q : ℂ) (m : ℕ) :
    (q ^ 2) ^ RNotesQseries.triangular m =
      q ^ ((2 * RNotesQseries.triangular m : ℕ) : ℤ) := by
  rw [zpow_natCast, pow_mul]

/-- The even Euler coefficient becomes the translated separated kernel. -/
theorem rawDoubleTerm_even (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) (r : ℕ) :
    rawDoubleTerm q (j, 2 * r) = evenKernel q (j + r, r) := by
  have htri := RNotesQseries.two_mul_triangular (2 * r)
  have hexp :
      (2 * j ^ 2 - j) +
          (-(2 * r : ℕ) + 2 * j * (2 * r : ℕ) +
            (2 * RNotesQseries.triangular (2 * r) : ℕ)) =
        (2 * (j + r) ^ 2 - (j + r)) +
          RNotesQseries.triangular (2 * r) := by
    push_cast
    push_cast at htri
    nlinarith
  unfold rawDoubleTerm evenKernel leftTerm
    PartII.Chapter01.Entry_1_4_6.eulerParameterTerm
  rw [thetaCoreTerm_eq_zpow q hq0 j,
    thetaCoreTerm_eq_zpow q hq0 (j + r),
    eulerCrossPower q hq0, eulerTriangularPower]
  simp only [Nat.cast_ofNat, Nat.cast_mul]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  rw [← zpow_natCast q (RNotesQseries.triangular (2 * r))]
  calc
    q ^ (2 * j ^ 2 - j) *
          (q ^ (-(2 * r : ℕ) + 2 * j * (2 * r : ℕ)) *
              q ^ ((2 * RNotesQseries.triangular (2 * r) : ℕ) : ℤ) *
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * r))⁻¹) =
        (q ^ (2 * j ^ 2 - j) *
            q ^ (-(2 * r : ℕ) + 2 * j * (2 * r : ℕ)) *
              q ^ ((2 * RNotesQseries.triangular (2 * r) : ℕ) : ℤ)) *
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * r))⁻¹ := by ring
    _ = q ^ ((2 * j ^ 2 - j) +
          (-(2 * r : ℕ) + 2 * j * (2 * r : ℕ) +
            (2 * RNotesQseries.triangular (2 * r) : ℕ))) *
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * r))⁻¹ := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
      (congr 2; ring)
    _ = q ^ ((2 * (j + r) ^ 2 - (j + r)) +
          RNotesQseries.triangular (2 * r)) *
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * r))⁻¹ := by
      rw [hexp]
    _ = q ^ (2 * (j + r) ^ 2 - (j + r)) *
          (q ^ (RNotesQseries.triangular (2 * r) : ℤ) *
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * r))⁻¹) := by
      rw [zpow_add₀ hq0]
      ring

/-- The odd Euler coefficient becomes the reflected separated kernel. -/
theorem rawDoubleTerm_odd (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) (r : ℕ) :
    rawDoubleTerm q (j, 2 * r + 1) = oddKernel q (-j - r, r) := by
  have htri := RNotesQseries.two_mul_triangular (2 * r + 1)
  have hexp :
      (2 * j ^ 2 - j) +
          (-(2 * r + 1 : ℕ) + 2 * j * (2 * r + 1 : ℕ) +
            (2 * RNotesQseries.triangular (2 * r + 1) : ℕ)) =
        (2 * (-j - r) ^ 2 - (-j - r)) +
          RNotesQseries.triangular (2 * r + 1) := by
    push_cast
    push_cast at htri
    nlinarith
  unfold rawDoubleTerm oddKernel leftTerm
    PartII.Chapter01.Entry_1_4_6.eulerParameterTerm
  rw [thetaCoreTerm_eq_zpow q hq0 j,
    thetaCoreTerm_eq_zpow q hq0 (-j - r),
    eulerCrossPower q hq0, eulerTriangularPower]
  simp only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  rw [← zpow_natCast q (RNotesQseries.triangular (2 * r + 1))]
  calc
    q ^ (2 * j ^ 2 - j) *
          (q ^ (-(2 * r + 1 : ℕ) + 2 * j * (2 * r + 1 : ℕ)) *
              q ^ ((2 * RNotesQseries.triangular (2 * r + 1) : ℕ) : ℤ) *
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * r + 1))⁻¹) =
        (q ^ (2 * j ^ 2 - j) *
            q ^ (-(2 * r + 1 : ℕ) + 2 * j * (2 * r + 1 : ℕ)) *
              q ^ ((2 * RNotesQseries.triangular (2 * r + 1) : ℕ) : ℤ)) *
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * r + 1))⁻¹ := by ring
    _ = q ^ ((2 * j ^ 2 - j) +
          (-(2 * r + 1 : ℕ) + 2 * j * (2 * r + 1 : ℕ) +
            (2 * RNotesQseries.triangular (2 * r + 1) : ℕ))) *
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * r + 1))⁻¹ := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
      (congr 2; ring)
    _ = q ^ ((2 * (-j - r) ^ 2 - (-j - r)) +
          RNotesQseries.triangular (2 * r + 1)) *
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * r + 1))⁻¹ := by
      rw [hexp]
    _ = q ^ (2 * (-j - r) ^ 2 - (-j - r)) *
          (q ^ (RNotesQseries.triangular (2 * r + 1) : ℤ) *
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * r + 1))⁻¹) := by
      rw [zpow_add₀ hq0]
      ring

/-! ### Absolute summability of the parity kernels -/

/-- The theta core is absolutely summable. -/
theorem thetaCoreTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (thetaCoreTerm q) := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]
    exact norm_q_sq_lt_one (q ^ 2) (norm_q_sq_lt_one q hq)
  first | exact thetaSummable_of_norm_mul_lt_one q (q ^ 3) (by simpa [show q * q ^ 3 = q ^ 4 by ring] using hq4)
        | (have hsimpa_aux := thetaSummable_of_norm_mul_lt_one q (q ^ 3) (by simpa [show q * q ^ 3 = q ^ 4 by ring] using hq4); simp [thetaCoreTerm, show q * q ^ 3 = q ^ 4 by ring] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := thetaSummable_of_norm_mul_lt_one q (q ^ 3) (by simpa [show q * q ^ 3 = q ^ 4 by ring] using hq4); simp [thetaCoreTerm, show q * q ^ 3 = q ^ 4 by ring] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta thetaCoreTerm; simpa [thetaCoreTerm, show q * q ^ 3 = q ^ 4 by ring] using thetaSummable_of_norm_mul_lt_one q (q ^ 3) (by simpa [show q * q ^ 3 = q ^ 4 by ring] using hq4))
        | simpa [thetaCoreTerm, show q * q ^ 3 = q ^ 4 by ring] using thetaSummable_of_norm_mul_lt_one q (q ^ 3) (by simpa [show q * q ^ 3 = q ^ 4 by ring] using hq4)

/-- The even separated kernel is absolutely summable. -/
theorem evenKernel_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (evenKernel q) := by
  have ht := thetaCoreTerm_summable q hq
  have hl : Summable (fun r : ℕ => leftTerm q (2 * r)) :=
    (leftTerm_summable q hq).comp_injective (fun _ _ h => by omega)
  have hmajor : Summable (fun p : ℤ × ℕ =>
      ‖thetaCoreTerm q p.1‖ * ‖leftTerm q (2 * p.2)‖) :=
    ht.norm.mul_of_nonneg hl.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  intro p
  simp [evenKernel]

/-- The odd separated kernel is absolutely summable. -/
theorem oddKernel_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (oddKernel q) := by
  have ht := thetaCoreTerm_summable q hq
  have hl : Summable (fun r : ℕ => leftTerm q (2 * r + 1)) :=
    (leftTerm_summable q hq).comp_injective (fun _ _ h => by omega)
  have hmajor : Summable (fun p : ℤ × ℕ =>
      ‖thetaCoreTerm q p.1‖ * ‖leftTerm q (2 * p.2 + 1)‖) :=
    ht.norm.mul_of_nonneg hl.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  intro p
  simp [oddKernel]

/-- The even restriction of the raw double series. -/
noncomputable def rawEvenTerm (q : ℂ) (p : ℤ × ℕ) : ℂ :=
  rawDoubleTerm q (p.1, 2 * p.2)

/-- The odd restriction of the raw double series. -/
noncomputable def rawOddTerm (q : ℂ) (p : ℤ × ℕ) : ℂ :=
  rawDoubleTerm q (p.1, 2 * p.2 + 1)

theorem rawEvenTerm_summable (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Summable (rawEvenTerm q) := by
  have h := (evenIndexEquiv.summable_iff (f := evenKernel q)).mpr
    (evenKernel_summable q hq)
  apply h.congr
  rintro ⟨j, r⟩
  simpa [rawEvenTerm, evenIndexEquiv, Function.comp_def] using
    (rawDoubleTerm_even q hq0 j r).symm

theorem rawOddTerm_summable (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Summable (rawOddTerm q) := by
  have h := (oddIndexEquiv.summable_iff (f := oddKernel q)).mpr
    (oddKernel_summable q hq)
  apply h.congr
  rintro ⟨j, r⟩
  simpa [rawOddTerm, oddIndexEquiv, Function.comp_def] using
    (rawDoubleTerm_odd q hq0 j r).symm

/-- Parity is an equivalence between two copies of the double lattice and
the original integer--natural lattice. -/
noncomputable def parityIndexEquiv :
    ((ℤ × ℕ) ⊕ (ℤ × ℕ)) ≃ (ℤ × ℕ) :=
  Equiv.ofBijective
    (fun x => match x with
      | Sum.inl p => (p.1, 2 * p.2)
      | Sum.inr p => (p.1, 2 * p.2 + 1))
    ⟨by
      intro x y hxy
      cases x with
      | inl x =>
          cases y with
          | inl y =>
              dsimp at hxy
              have hpair : x = y := by
                have hfst := congrArg (fun p : ℤ × ℕ => p.1) hxy
                have hsnd := congrArg (fun p : ℤ × ℕ => p.2) hxy
                ext
                · exact hfst
                · dsimp at hsnd
                  have := hsnd
                  omega
              exact congrArg Sum.inl hpair
          | inr y =>
              dsimp at hxy
              have := congrArg Prod.snd hxy
              dsimp at this
              omega
      | inr x =>
          cases y with
          | inl y =>
              dsimp at hxy
              have := congrArg Prod.snd hxy
              dsimp at this
              omega
          | inr y =>
              dsimp at hxy
              have hpair : x = y := by
                have hfst := congrArg (fun p : ℤ × ℕ => p.1) hxy
                have hsnd := congrArg (fun p : ℤ × ℕ => p.2) hxy
                ext
                · exact hfst
                · dsimp at hsnd
                  have := hsnd
                  omega
              exact congrArg Sum.inr hpair,
    by
      rintro ⟨j, m⟩
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨Sum.inl (j, r), ?_⟩
        ext <;> simp_all [two_mul]
      · refine ⟨Sum.inr (j, r), ?_⟩
        ext <;> simp_all [two_mul]⟩

/-- The full Euler double series is absolutely summable. -/
theorem rawDoubleTerm_summable (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Summable (rawDoubleTerm q) := by
  let f : ((ℤ × ℕ) ⊕ (ℤ × ℕ)) → ℂ :=
    Sum.elim (rawEvenTerm q) (rawOddTerm q)
  have hf : Summable f := by
    apply Summable.sum f
    · simpa [f, Function.comp_def] using rawEvenTerm_summable q hq hq0
    · simpa [f, Function.comp_def] using rawOddTerm_summable q hq hq0
  have hcomp : Summable (rawDoubleTerm q ∘ parityIndexEquiv) := by
    apply hf.congr
    intro x
    cases x <;> rfl
  exact (parityIndexEquiv.summable_iff (f := rawDoubleTerm q)).mp hcomp

/-! ### Evaluation of the double series in its two orders -/

/-- Euler's product series evaluates one fixed theta row. -/
theorem rawDouble_row (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (j : ℤ) :
    (∑' m : ℕ, rawDoubleTerm q (j, m)) = shiftedTailTerm q j := by
  have hq2 := norm_q_sq_lt_one q hq
  calc
    (∑' m : ℕ, rawDoubleTerm q (j, m)) =
        thetaCoreTerm q j *
          PartII.Chapter01.Entry_1_4_6.eulerParameterSeries
            (q ^ 2) (q⁻¹ * (q ^ 2) ^ j) := by
      rw [PartII.Chapter01.Entry_1_4_6.eulerParameterSeries,
        ← tsum_mul_left]
      apply tsum_congr
      intro m
      rfl
    _ = thetaCoreTerm q j *
        qPochhammerInfinity (-(q⁻¹ * (q ^ 2) ^ j) * (q ^ 2)) (q ^ 2) := by
      rw [PartII.Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) (q⁻¹ * (q ^ 2) ^ j) hq2]
    _ = shiftedTailTerm q j := by
      unfold shiftedTailTerm
      congr 2
      field_simp [hq0]

/-- Summing the Euler rows recovers the shifted-tail series. -/
theorem shiftedTail_sum_eq_rawDouble (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    (∑' j : ℤ, shiftedTailTerm q j) =
      ∑' p : ℤ × ℕ, rawDoubleTerm q p := by
  have hraw := rawDoubleTerm_summable q hq hq0
  calc
    (∑' j : ℤ, shiftedTailTerm q j) =
        ∑' j : ℤ, ∑' m : ℕ, rawDoubleTerm q (j, m) := by
      apply tsum_congr
      intro j
      exact (rawDouble_row q hq hq0 j).symm
    _ = ∑' p : ℤ × ℕ, rawDoubleTerm q p := hraw.tsum_prod.symm

/-- The even separated kernel factors into theta and left-series sums. -/
theorem evenKernel_sum (q : ℂ) (hq : chapterDomain q) :
    (∑' p : ℤ × ℕ, evenKernel q p) =
      (∑' j : ℤ, thetaCoreTerm q j) *
        (∑' r : ℕ, leftTerm q (2 * r)) := by
  have hkernel := evenKernel_summable q hq
  calc
    (∑' p : ℤ × ℕ, evenKernel q p) =
        ∑' j : ℤ, ∑' r : ℕ,
          thetaCoreTerm q j * leftTerm q (2 * r) := by
      simpa [evenKernel] using hkernel.tsum_prod
    _ = ∑' j : ℤ,
        thetaCoreTerm q j * (∑' r : ℕ, leftTerm q (2 * r)) := by
      apply tsum_congr
      intro j
      rw [tsum_mul_left]
    _ = _ := by rw [tsum_mul_right]

/-- The odd separated kernel has the analogous factorization. -/
theorem oddKernel_sum (q : ℂ) (hq : chapterDomain q) :
    (∑' p : ℤ × ℕ, oddKernel q p) =
      (∑' j : ℤ, thetaCoreTerm q j) *
        (∑' r : ℕ, leftTerm q (2 * r + 1)) := by
  have hkernel := oddKernel_summable q hq
  calc
    (∑' p : ℤ × ℕ, oddKernel q p) =
        ∑' j : ℤ, ∑' r : ℕ,
          thetaCoreTerm q j * leftTerm q (2 * r + 1) := by
      simpa [oddKernel] using hkernel.tsum_prod
    _ = ∑' j : ℤ,
        thetaCoreTerm q j * (∑' r : ℕ, leftTerm q (2 * r + 1)) := by
      apply tsum_congr
      intro j
      rw [tsum_mul_left]
    _ = _ := by rw [tsum_mul_right]

/-- Reindexing the even raw restriction gives the even separated kernel. -/
theorem rawEven_sum (q : ℂ) (hq0 : q ≠ 0) :
    (∑' p : ℤ × ℕ, rawEvenTerm q p) =
      ∑' p : ℤ × ℕ, evenKernel q p := by
  calc
    (∑' p : ℤ × ℕ, rawEvenTerm q p) =
        ∑' p : ℤ × ℕ, evenKernel q (evenIndexEquiv p) := by
      apply tsum_congr
      rintro ⟨j, r⟩
      exact rawDoubleTerm_even q hq0 j r
    _ = _ := evenIndexEquiv.tsum_eq (evenKernel q)

/-- Reindexing the odd raw restriction gives the odd separated kernel. -/
theorem rawOdd_sum (q : ℂ) (hq0 : q ≠ 0) :
    (∑' p : ℤ × ℕ, rawOddTerm q p) =
      ∑' p : ℤ × ℕ, oddKernel q p := by
  calc
    (∑' p : ℤ × ℕ, rawOddTerm q p) =
        ∑' p : ℤ × ℕ, oddKernel q (oddIndexEquiv p) := by
      apply tsum_congr
      rintro ⟨j, r⟩
      exact rawDoubleTerm_odd q hq0 j r
    _ = _ := oddIndexEquiv.tsum_eq (oddKernel q)

/-- Parity and the two affine theta changes factor the raw double series. -/
theorem rawDouble_sum_factor (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑' p : ℤ × ℕ, rawDoubleTerm q p) =
      ramanujanTheta q (q ^ 3) * leftSeries q := by
  have he := rawEvenTerm_summable q hq hq0
  have ho := rawOddTerm_summable q hq hq0
  let f : ((ℤ × ℕ) ⊕ (ℤ × ℕ)) → ℂ :=
    Sum.elim (rawEvenTerm q) (rawOddTerm q)
  have hsum :
      (∑' x, f x) =
        (∑' p, rawEvenTerm q p) + ∑' p, rawOddTerm q p := by
    have hleft : HasSum (f ∘ Sum.inl) (∑' p, rawEvenTerm q p) := by
      simpa [f, Function.comp_def] using he.hasSum
    have hright : HasSum (f ∘ Sum.inr) (∑' p, rawOddTerm q p) := by
      simpa [f, Function.comp_def] using ho.hasSum
    exact (hleft.sum hright).tsum_eq
  have hparity := tsum_even_add_odd
    (f := leftTerm q)
    ((leftTerm_summable q hq).comp_injective (fun _ _ h => by omega))
    ((leftTerm_summable q hq).comp_injective (fun _ _ h => by omega))
  calc
    (∑' p : ℤ × ℕ, rawDoubleTerm q p) =
        ∑' x, rawDoubleTerm q (parityIndexEquiv x) := by
      exact (parityIndexEquiv.tsum_eq (rawDoubleTerm q)).symm
    _ = ∑' x, f x := by
      apply tsum_congr
      intro x
      cases x <;> rfl
    _ = (∑' p, rawEvenTerm q p) + ∑' p, rawOddTerm q p := hsum
    _ = (∑' p, evenKernel q p) + ∑' p, oddKernel q p := by
      rw [rawEven_sum q hq0, rawOdd_sum q hq0]
    _ = (∑' j : ℤ, thetaCoreTerm q j) *
          ((∑' r : ℕ, leftTerm q (2 * r)) +
            ∑' r : ℕ, leftTerm q (2 * r + 1)) := by
      rw [evenKernel_sum q hq, oddKernel_sum q hq]
      ring
    _ = ramanujanTheta q (q ^ 3) * leftSeries q := by
      rw [hparity]
      rfl

/-! ## Jacobi product simplification and the source identity -/

/-- Jacobi's triple product and elementary sign/parity splittings produce
the exact product normalization printed in Entry 3.6.2. -/
theorem thetaProduct_eq_sourceProduct (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    ramanujanTheta q (q ^ 3) =
      qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by
  have hq2 := norm_q_sq_lt_one q hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]
    exact norm_q_sq_lt_one (q ^ 2) hq2
  have hjac := ramanujanTheta_eq_thetaProduct
    q (q ^ 3) hq0 (pow_ne_zero 3 hq0)
    (by simpa [show q * q ^ 3 = q ^ 4 by ring] using hq4)
  have hodd := qPochhammerInfinity_even_odd (-q) (q ^ 2) hq2
  have hodd' :
      qPochhammerInfinity (-q) (q ^ 2) =
        qPochhammerInfinity (-q) (q ^ 4) *
          qPochhammerInfinity (-(q ^ 3)) (q ^ 4) := by
    (convert hodd using 1; ring_nf)
  calc
    ramanujanTheta q (q ^ 3) = ramanujanThetaProduct q (q ^ 3) := hjac
    _ = qPochhammerInfinity (-q) (q ^ 4) *
          qPochhammerInfinity (-(q ^ 3)) (q ^ 4) *
            qPochhammerInfinity (q ^ 4) (q ^ 4) := by
      unfold ramanujanThetaProduct
      rw [show q * q ^ 3 = q ^ 4 by ring]
    _ = qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by
      rw [hodd']

/-- At `q=0`, only the zeroth left and first-right summands survive. -/
theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm, RNotes.Upstream.finiteQPoch]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have htri := RNotesQseries.two_mul_triangular n
    have htriPos : 0 < RNotesQseries.triangular n := by nlinarith
    simp [leftTerm, zero_pow (Nat.ne_of_gt htriPos)]

/-- The first right series has value one at zero. -/
theorem firstRightSeries_zero : firstRightSeries 0 = 1 := by
  rw [firstRightSeries, tsum_eq_single 0]
  · simp [firstRightTerm, RNotes.Upstream.finiteQPoch]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hexp : 0 < n ^ 2 + n := by nlinarith
    simp [firstRightTerm, zero_pow (Nat.ne_of_gt hexp)]

/-- Every term of the shifted second right series vanishes at zero. -/
theorem secondRightSeries_zero : secondRightSeries 0 = 0 := by
  rw [secondRightSeries]
  have hzero : (fun n : ℕ => secondRightTerm 0 n) = fun _ => 0 := by
    funext n
    have hk : 0 < n + 1 := by omega
    have hlt : n + 1 < 2 * (n + 1) ^ 2 := by nlinarith
    have hexp : 0 < 2 * (n + 1) ^ 2 - (n + 1) := by
      exact Nat.sub_pos_of_lt hlt
    simp [secondRightTerm, zero_pow (Nat.ne_of_gt hexp)]
  rw [hzero]
  exact tsum_zero

/-- Entry 3.6.2 at the degenerate base `q=0`. -/
theorem statement_zero : statement 0 := by
  rw [statement, leftSeries_zero, firstRightSeries_zero,
    secondRightSeries_zero]
  simp [PartII.Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]

theorem sourceProofChain (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    firstRightSeries q + secondRightSeries q =
        (∑' j : ℤ, bilateralSourceTerm q j) ∧
      qPochhammerInfinity (-q) (q ^ 2) *
          (∑' j : ℤ, bilateralSourceTerm q j) =
        (∑' j : ℤ, shiftedTailTerm q j) ∧
      (∑' j : ℤ, shiftedTailTerm q j) =
        (∑' p : ℤ × ℕ, rawDoubleTerm q p) ∧
      (∑' p : ℤ × ℕ, rawDoubleTerm q p) =
        ramanujanTheta q (q ^ 3) * leftSeries q ∧
      ramanujanTheta q (q ^ 3) =
        qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by
  exact ⟨(bilateralSource_sum q hq).symm,
    normalized_bilateral_sum q hq hq0,
    shiftedTail_sum_eq_rawDouble q hq hq0,
    rawDouble_sum_factor q hq hq0,
    thetaProduct_eq_sourceProduct q hq hq0⟩

theorem statement_proof (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact statement_zero
  · have hbilateral := bilateralSource_sum q hq
    have hnormalized := normalized_bilateral_sum q hq hq0
    have hrows := shiftedTail_sum_eq_rawDouble q hq hq0
    have hfactor := rawDouble_sum_factor q hq hq0
    have htheta := thetaProduct_eq_sourceProduct q hq hq0
    have hinf : qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq )
        (norm_q_sq_lt_one q hq)
    rw [statement, ← hbilateral]
    apply mul_left_cancel₀ hinf
    calc
      qPochhammerInfinity (-q) (q ^ 2) *
          (qPochhammerInfinity (q ^ 4) (q ^ 4) * leftSeries q) =
        ramanujanTheta q (q ^ 3) * leftSeries q := by rw [htheta]; ring
      _ = ∑' p : ℤ × ℕ, rawDoubleTerm q p := hfactor.symm
      _ = ∑' j : ℤ, shiftedTailTerm q j := hrows.symm
      _ = qPochhammerInfinity (-q) (q ^ 2) *
          (∑' j : ℤ, bilateralSourceTerm q j) := hnormalized.symm


end RNotes.PartII.Chapter03.Entry_3_6_2


