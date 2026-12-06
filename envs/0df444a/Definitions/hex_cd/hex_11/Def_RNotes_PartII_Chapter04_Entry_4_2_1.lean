-- Prove2me | Definitions.hex_cd.hex_11.Def_RNotes_PartII_Chapter04_Entry_4_2_1
-- name    : RNotes_PartII_Chapter04_Entry_4_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:47:22.72835+00:00
-- url     : https://prove2.me/theorems/cd115713-cd3f-5f22-a89a-14a7797eed46
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_1
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_1 of the rnote repository at 10f18208.

import Definitions.hex_64.hex_17.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Limit

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.1

The middle series is represented by its polynomial continuation at `a=1`.
Its second equality is the source's term split and index shift, formalized
without dividing by `(a*q;q)_∞`; this keeps the argument valid at every
complex parameter.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_1

open RNotes
open RNotes.Foundation.BaileyUnitPair

noncomputable def regularizedAlphaCore (a q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      Upstream.finiteQPoch (a * q) q n *
        (1 - a * q ^ (2 * (n + 1)))

noncomputable def middleTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * regularizedAlphaCore a q n * a ^ (2 * n) *
    q ^ (2 * n ^ 2 + Nat.choose n 2) /
      Upstream.finiteQPoch q q n

noncomputable def middleSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, middleTerm a q n

/-- Ramanujan's exponent `n(5n-1)/2`, normalized to avoid truncated
subtraction and division in later coefficient calculations. -/
def sourceMiddleExponent (n : ℕ) : ℕ :=
  2 * n ^ 2 + Nat.choose n 2

/-- The exponent normalization agrees with the printed quadratic exponent. -/
theorem sourceMiddleExponent_eq_printed (n : ℕ) :
    sourceMiddleExponent n = n * (5 * n - 1) / 2 := by
  cases n with
  | zero => simp [sourceMiddleExponent]
  | succ n =>
      have heven : 2 ∣ (n + 1) * (5 * (n + 1) - 1) := by
        rcases Nat.even_or_odd' (n + 1) with ⟨k, hk | hk⟩
        · rw [hk]
          exact ⟨k * (5 * (2 * k) - 1), by ring⟩
        · rw [hk]
          have hfactor : 5 * (2 * k + 1) - 1 = 2 * (5 * k + 2) := by
            omega
          rw [hfactor]
          exact ⟨(2 * k + 1) * (5 * k + 2), by ring⟩
      have hprinted :
          2 * ((n + 1) * (5 * (n + 1) - 1) / 2) =
            (n + 1) * (5 * (n + 1) - 1) :=
        Nat.mul_div_cancel' heven
      have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq (n + 1)
      have hsub : 5 * (n + 1) - 1 + 1 = 5 * (n + 1) := by omega
      unfold sourceMiddleExponent
      nlinarith

/-- Ramanujan's exponent `n(5n+1)/2`, in the normalization used by the
third series. -/
def sourceThirdExponent (n : ℕ) : ℕ :=
  sourceMiddleExponent n + n

theorem sourceThirdExponent_eq_printed (n : ℕ) :
    sourceThirdExponent n = n * (5 * n + 1) / 2 := by
  have heven : 2 ∣ n * (5 * n + 1) := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · rw [hk]
      exact ⟨k * (5 * (2 * k) + 1), by ring⟩
    · rw [hk]
      exact ⟨(2 * k + 1) * (5 * k + 3), by ring⟩
  have hprinted : 2 * (n * (5 * n + 1) / 2) = n * (5 * n + 1) :=
    Nat.mul_div_cancel' heven
  have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  unfold sourceThirdExponent sourceMiddleExponent
  nlinarith

/-- The middle summand with the quotient by `1-a` exactly as printed.  Lean's
value at `a=1` is not the source's removable interpretation. -/
noncomputable def printedMiddleTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch a q n *
      (1 - a * q ^ (2 * n)) * a ^ (2 * n) *
      q ^ sourceMiddleExponent n /
    (Upstream.finiteQPoch q q n * (1 - a))

noncomputable def printedMiddleSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, printedMiddleTerm a q n

noncomputable def baseTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch (a * q) q n * a ^ (2 * n) *
    q ^ (2 * n ^ 2 + Nat.choose n 2 + n) /
      Upstream.finiteQPoch q q n

noncomputable def shiftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  -baseTerm a q n * (a ^ 2 * q ^ (4 * n + 2))

noncomputable def thirdTerm (a q : ℂ) (n : ℕ) : ℂ :=
  baseTerm a q n * (1 - a ^ 2 * q ^ (4 * n + 2))

noncomputable def thirdSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, thirdTerm a q n

theorem printedMiddleTerm_eq_genericMiddleTerm (a q : ℂ) (n : ℕ) :
    printedMiddleTerm a q n = genericMiddleTerm a q n := by
  unfold printedMiddleTerm genericMiddleTerm classicalUnitAlpha
    sourceMiddleExponent
  ring

theorem printedMiddleSeries_eq_genericMiddleSeries (a q : ℂ) :
    printedMiddleSeries a q = genericMiddleSeries a q := by
  unfold printedMiddleSeries genericMiddleSeries
  exact tsum_congr (printedMiddleTerm_eq_genericMiddleTerm a q)

theorem regularizedAlphaCore_eq_quotient
    (a q : ℂ) (ha : 1 - a ≠ 0) (n : ℕ) :
    regularizedAlphaCore a q n =
      Upstream.finiteQPoch a q n * (1 - a * q ^ (2 * n)) / (1 - a) := by
  cases n with
  | zero => simp [regularizedAlphaCore, ha]
  | succ n =>
      have hsplit := finiteQPoch_add a q 1 n
      have hfirst : Upstream.finiteQPoch a q 1 = 1 - a := by
        simp
      rw [regularizedAlphaCore]
      rw [show n + 1 = 1 + n by omega, hsplit, hfirst]
      field_simp [ha]

theorem middleTerm_eq_genericMiddleTerm
    (a q : ℂ) (ha : 1 - a ≠ 0) (n : ℕ) :
    middleTerm a q n = genericMiddleTerm a q n := by
  rw [middleTerm, genericMiddleTerm, classicalUnitAlpha,
    regularizedAlphaCore_eq_quotient a q ha n]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem middleTerm_zero (a q : ℂ) : middleTerm a q 0 = baseTerm a q 0 := by
  simp [middleTerm, baseTerm, regularizedAlphaCore]

theorem middleTerm_succ_split
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    middleTerm a q (n + 1) =
      shiftTerm a q n + baseTerm a q (n + 1) := by
  have hqden := finiteEulerPochhammer_ne_zero q hq n
  have hqfac : 1 - q ^ (n + 1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hnorm := congrArg norm heq
    rw [norm_pow, norm_one] at hnorm
    have hlt := pow_lt_one₀ (norm_nonneg q) hq (by omega : n + 1 ≠ 0)
    linarith
  have hqdenSucc := finiteEulerPochhammer_ne_zero q hq (n + 1)
  have hsplit :
      1 - a * q ^ (2 * (n + 1)) =
        (1 - q ^ (n + 1)) + q ^ (n + 1) * (1 - a * q ^ (n + 1)) := by
    ring
  have hqPoch := Upstream.finiteQPoch_succ q q n
  have haqPoch := Upstream.finiteQPoch_succ (a * q) q n
  have hqnext : q * q ^ n = q ^ (n + 1) := by
    rw [pow_succ]
    ring
  have haqnext : a * q * q ^ n = a * q ^ (n + 1) := by
    rw [pow_succ]
    ring
  rw [hqnext] at hqPoch
  rw [haqnext] at haqPoch
  have hchoose : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
    rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
    simp [Nat.choose_one_right, Nat.add_comm]
  rw [middleTerm, regularizedAlphaCore, shiftTerm, baseTerm, baseTerm,
    hsplit, hqPoch, haqPoch, hchoose]
  field_simp [hqden, hqfac, hqdenSucc]
  ring

theorem thirdTerm_eq_base_add_shift (a q : ℂ) (n : ℕ) :
    thirdTerm a q n = baseTerm a q n + shiftTerm a q n := by
  unfold thirdTerm shiftTerm
  ring

theorem baseTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (baseTerm a q) := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Cpoch, hCpoch⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a * q) q hq
  have hinf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cinv, hCinv⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hinf
  have hCpoch0 : 0 ≤ Cpoch :=
    (norm_nonneg (Upstream.finiteQPoch (a * q) q 0)).trans (hCpoch 0)
  have hCinv0 : 0 ≤ Cinv :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCinv 0)
  let C : ℝ := Cpoch * Cinv
  have hmajor : Summable (fun n : ℕ =>
      C * ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖) :=
    (summable_thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) hq4).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hextra : ‖q‖ ^ (Nat.choose n 2 + n) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hweight :
      ‖a‖ ^ (2 * n) * ‖q‖ ^ (2 * n ^ 2) =
        ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖ := by
    simpa only [norm_mul, norm_pow] using
      congrArg norm (doubledQuadraticWeight_eq_thetaNatTerm a q n)
  rw [baseTerm, div_eq_mul_inv]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  rw [show 2 * n ^ 2 + Nat.choose n 2 + n =
      2 * n ^ 2 + (Nat.choose n 2 + n) by omega,
    pow_add]
  have hcoeff :
      ‖Upstream.finiteQPoch (a * q) q n‖ *
          ‖q‖ ^ (Nat.choose n 2 + n) *
          ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤
        Cpoch * 1 * Cinv := by
    exact mul_le_mul
      (mul_le_mul (hCpoch n) hextra
        (pow_nonneg (norm_nonneg q) _) hCpoch0)
      (hCinv n) (norm_nonneg _)
      (mul_nonneg hCpoch0 zero_le_one)
  unfold C
  calc
    _ = ‖Upstream.finiteQPoch (a * q) q n‖ *
        (‖a‖ ^ (2 * n) * ‖q‖ ^ (2 * n ^ 2)) *
        ‖q‖ ^ (Nat.choose n 2 + n) *
        ‖(Upstream.finiteQPoch q q n)⁻¹‖ := by ring
    _ = ‖Upstream.finiteQPoch (a * q) q n‖ *
        ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖ *
        ‖q‖ ^ (Nat.choose n 2 + n) *
        ‖(Upstream.finiteQPoch q q n)⁻¹‖ := by rw [hweight]
    _ ≤ ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖ *
        (Cpoch * 1 * Cinv) := by
      rw [show
        ‖Upstream.finiteQPoch (a * q) q n‖ *
              ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖ *
              ‖q‖ ^ (Nat.choose n 2 + n) *
              ‖(Upstream.finiteQPoch q q n)⁻¹‖ =
            ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖ *
              (‖Upstream.finiteQPoch (a * q) q n‖ *
                ‖q‖ ^ (Nat.choose n 2 + n) *
                ‖(Upstream.finiteQPoch q q n)⁻¹‖) by ring]
      exact mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
    _ = (Cpoch * Cinv) *
        ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖ := by ring

theorem shiftTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (shiftTerm a q) := by
  have hbase := baseTerm_summable a q hq
  have hmajor : Summable (fun n : ℕ => ‖a ^ 2‖ * ‖baseTerm a q n‖) :=
    hbase.norm.mul_left ‖a ^ 2‖
  apply hmajor.of_norm_bounded
  intro n
  have hqpow : ‖q ^ (4 * n + 2)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  rw [shiftTerm, norm_mul, norm_neg, norm_mul]
  calc
    ‖baseTerm a q n‖ * (‖a ^ 2‖ * ‖q ^ (4 * n + 2)‖) ≤
        ‖baseTerm a q n‖ * (‖a ^ 2‖ * 1) := by gcongr
    _ = ‖a ^ 2‖ * ‖baseTerm a q n‖ := by ring

theorem middleTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (middleTerm a q) := by
  have hshift := shiftTerm_summable a q hq
  have hbaseTail : Summable (fun n : ℕ => baseTerm a q (n + 1)) :=
    (summable_nat_add_iff 1).2 (baseTerm_summable a q hq)
  have htail : Summable (fun n : ℕ => middleTerm a q (n + 1)) := by
    apply (hshift.add hbaseTail).congr
    intro n
    exact (middleTerm_succ_split a q hq n).symm
  exact (summable_nat_add_iff 1).1 htail

theorem middleSeries_eq_genericMiddleSeries
    (a q : ℂ) (ha : 1 - a ≠ 0) :
    middleSeries a q = genericMiddleSeries a q := by
  unfold middleSeries genericMiddleSeries
  apply tsum_congr
  exact middleTerm_eq_genericMiddleTerm a q ha

theorem thirdTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (thirdTerm a q) := by
  apply ((baseTerm_summable a q hq).add (shiftTerm_summable a q hq)).congr
  intro n
  exact (thirdTerm_eq_base_add_shift a q n).symm

/-- The source's index shift proves the second equality for every complex
`a`; no exceptional product or removable quotient remains in this form. -/
theorem second_identity (a q : ℂ) (hq : ‖q‖ < 1) :
    middleSeries a q = thirdSeries a q := by
  have hmiddle := middleTerm_summable a q hq
  have hbase := baseTerm_summable a q hq
  have hshift := shiftTerm_summable a q hq
  have hbaseTail : Summable (fun n : ℕ => baseTerm a q (n + 1)) :=
    (summable_nat_add_iff 1).2 hbase
  have hmiddleSplit := hmiddle.sum_add_tsum_nat_add 1
  have hbaseSplit := hbase.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hmiddleSplit hbaseSplit
  unfold middleSeries thirdSeries
  calc
    (∑' n : ℕ, middleTerm a q n) =
        middleTerm a q 0 + ∑' n : ℕ, middleTerm a q (n + 1) :=
      hmiddleSplit.symm
    _ = baseTerm a q 0 +
        ∑' n : ℕ, (shiftTerm a q n + baseTerm a q (n + 1)) := by
      rw [middleTerm_zero]
      congr 1
      apply tsum_congr
      exact middleTerm_succ_split a q hq
    _ = baseTerm a q 0 +
        ((∑' n : ℕ, shiftTerm a q n) +
          ∑' n : ℕ, baseTerm a q (n + 1)) := by
      rw [hshift.tsum_add hbaseTail]
    _ = (∑' n : ℕ, baseTerm a q n) +
        ∑' n : ℕ, shiftTerm a q n := by
      rw [← hbaseSplit]
      ring
    _ = ∑' n : ℕ, (baseTerm a q n + shiftTerm a q n) :=
      (hbase.tsum_add hshift).symm
    _ = ∑' n : ℕ, thirdTerm a q n := by
      apply tsum_congr
      intro n
      exact (thirdTerm_eq_base_add_shift a q n).symm

/-- The first equality on the regular Bailey-pair locus, now expressed with
the polynomial continuation of the source middle summand. -/
theorem first_identity_regularized
    (a q : ℂ) (hreg : PairRegular a q) :
    qPochhammerInfinity (a * q) q * leftSeries a q = middleSeries a q := by
  have ha : 1 - a ≠ 0 := by simpa using hreg.2 0
  rw [middleSeries_eq_genericMiddleSeries a q ha]
  exact first_identity_regular a q hreg

end RNotes.PartII.Chapter04.Entry_4_2_1


