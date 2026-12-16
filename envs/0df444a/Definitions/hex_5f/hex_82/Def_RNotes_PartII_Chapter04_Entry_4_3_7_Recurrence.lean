-- Prove2me | Definitions.hex_5f.hex_82.Def_RNotes_PartII_Chapter04_Entry_4_3_7_Recurrence
-- name    : RNotes_PartII_Chapter04_Entry_4_3_7_Recurrence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:23:51.286158+00:00
-- url     : https://prove2.me/theorems/5f822536-652a-50e5-a8d3-0d82ad3be472
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_7_Recurrence
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_7_Recurrence` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_7_Recurrence of the rnote repository at ff7e780a.

import Definitions.hex_bf.hex_a4.Def_RNotes_PartII_Chapter04_Entry_4_3_7_Analytic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.7: summability and q-difference recurrence

The two cleared series are absolutely summable on the full Chapter 4 disk.
This justifies the editors' split-and-reindex argument without restoring any
of the parameter-dependent source denominators.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_7

open RNotes
open scoped BigOperators

noncomputable section

open RNotes.PartII.Chapter04.Entry_4_3_5

/-- The right summand with its elementary polynomial factor removed. -/
noncomputable def rightCoreTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) q n * H435 a b q n * a ^ n *
      q ^ (n * (5 * n + 1) / 2) * bTail b q n /
    Upstream.finiteQPoch q q n

theorem clearedLeftTerm_summable
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (clearedLeftTerm a b q) := by
  let K : ℝ := ‖b‖ + ‖-(a ^ 2 * q ^ 2)‖
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Ct, hCt0, hCt⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      q hq ‖a‖ (norm_nonneg a)
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler
  let D : ℝ := Ct * Ct * Cq
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hH0 := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
    b (-(a ^ 2 * q ^ 2)) (q ^ 2) hq2 n
  have hH : ‖H435 a b q n‖ ≤ K ^ n := by
    unfold H435
    simpa [K] using hH0
  have hpos : ‖aPositiveInfinity a q‖ ≤ Ct := by
    rw [aPositiveInfinity_eq_denominatorTail]
    exact hCt (-a) (by simp) 0
  have hneg : ‖aNegativeEvenTail a q n‖ ≤ Ct := by
    rw [aNegativeEvenTail_eq_denominatorTail]
    exact hCt a le_rfl (2 * n)
  have hweight :
      ‖q ^ (n * (n + 1))‖ ≤ ‖q ^ (n ^ 2)‖ := by
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  unfold clearedLeftTerm
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow]
  have h1 :
      (1 * ‖H435 a b q n‖) * ‖q‖ ^ (n * (n + 1)) ≤
        K ^ n * ‖q‖ ^ (n ^ 2) := by
    exact mul_le_mul (by simpa using hH)
      (by simpa [norm_pow] using hweight) (by positivity) (by positivity)
  have h2 :
      ((1 * ‖H435 a b q n‖) * ‖q‖ ^ (n * (n + 1))) *
          ‖aPositiveInfinity a q‖ ≤
        (K ^ n * ‖q‖ ^ (n ^ 2)) * Ct :=
    mul_le_mul h1 hpos (norm_nonneg _) (by positivity)
  have h3 :
      (((1 * ‖H435 a b q n‖) * ‖q‖ ^ (n * (n + 1))) *
          ‖aPositiveInfinity a q‖) * ‖aNegativeEvenTail a q n‖ ≤
        ((K ^ n * ‖q‖ ^ (n ^ 2)) * Ct) * Ct :=
    mul_le_mul h2 hneg (norm_nonneg _) (by positivity)
  have h4 :
      ((((1 * ‖H435 a b q n‖) * ‖q‖ ^ (n * (n + 1))) *
          ‖aPositiveInfinity a q‖) * ‖aNegativeEvenTail a q n‖) *
          ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
        (((K ^ n * ‖q‖ ^ (n ^ 2)) * Ct) * Ct) * Cq :=
    mul_le_mul h3 (hCq n) (norm_nonneg _) (by positivity)
  convert h4 using 1 <;> (try rfl)
  dsimp [D]
  ring

theorem clearedRightTerm_summable
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (clearedRightTerm a b q) := by
  let P : ℝ := 1 + ‖a‖ * ‖q‖
  let B : ℝ := ‖b‖ + ‖-(a ^ 2 * q ^ 2)‖
  let K : ℝ := P * B * ‖a‖
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hP0 hB0) (norm_nonneg a)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Cb, hCb0, hCb⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      (q ^ 2) hq2 ‖b‖ (norm_nonneg b)
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  let D : ℝ := (1 + ‖a‖ ^ 2) * Cb * Cq
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hfinite := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
    q q a ‖a‖ hq (norm_nonneg a) le_rfl n
  have hfinite' : ‖Upstream.finiteQPoch (a * q) q n‖ ≤ P ^ n := by
    simpa [P] using hfinite
  have hH0 := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
    b (-(a ^ 2 * q ^ 2)) (q ^ 2) hq2 n
  have hH : ‖H435 a b q n‖ ≤ B ^ n := by
    unfold H435
    simpa [B] using hH0
  have hfactor : ‖1 - a ^ 2 * q ^ (4 * n + 2)‖ ≤ 1 + ‖a‖ ^ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖a ^ 2 * q ^ (4 * n + 2)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖a‖ ^ 2 := by
        rw [norm_one, norm_mul, norm_pow, norm_pow]
        have hp : ‖q‖ ^ (4 * n + 2) ≤ 1 :=
          pow_le_one₀ (norm_nonneg q) hq.le
        nlinarith [norm_nonneg a]
  have hcoef :
      ‖Upstream.finiteQPoch (a * q) q n‖ * ‖H435 a b q n‖ *
          ‖a‖ ^ n ≤ K ^ n := by
    calc
      _ ≤ P ^ n * B ^ n * ‖a‖ ^ n := by gcongr
      _ = K ^ n := by dsimp [K]; rw [mul_pow, mul_pow]
  have hexp : n ^ 2 ≤ n * (5 * n + 1) / 2 := by
    rw [sourceExponent437_eq]
    omega
  have hweight :
      ‖q ^ (n * (5 * n + 1) / 2)‖ ≤ ‖q ^ (n ^ 2)‖ := by
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  have htail : ‖bTail b q n‖ ≤ Cb := by
    rw [bTail_eq_denominatorTail]
    exact hCb (-b) (by simp) n
  unfold clearedRightTerm
  simp only [div_eq_mul_inv, norm_mul, norm_pow]
  have h1 :
      (‖Upstream.finiteQPoch (a * q) q n‖ * ‖H435 a b q n‖ *
          ‖a‖ ^ n) * ‖1 - a ^ 2 * q ^ (4 * n + 2)‖ ≤
        K ^ n * (1 + ‖a‖ ^ 2) :=
    mul_le_mul hcoef hfactor (norm_nonneg _) (by positivity)
  have h2 :
      ((‖Upstream.finiteQPoch (a * q) q n‖ * ‖H435 a b q n‖ *
          ‖a‖ ^ n) * ‖1 - a ^ 2 * q ^ (4 * n + 2)‖) *
          ‖q‖ ^ (n * (5 * n + 1) / 2) ≤
        (K ^ n * (1 + ‖a‖ ^ 2)) * ‖q‖ ^ (n ^ 2) := by
    exact mul_le_mul h1 (by simpa [norm_pow] using hweight)
      (by positivity) (by positivity)
  have h3 :
      (((‖Upstream.finiteQPoch (a * q) q n‖ * ‖H435 a b q n‖ *
          ‖a‖ ^ n) * ‖1 - a ^ 2 * q ^ (4 * n + 2)‖) *
          ‖q‖ ^ (n * (5 * n + 1) / 2)) * ‖bTail b q n‖ ≤
        ((K ^ n * (1 + ‖a‖ ^ 2)) * ‖q‖ ^ (n ^ 2)) * Cb :=
    mul_le_mul h2 htail (norm_nonneg _) (by positivity)
  have h4 :
      ((((‖Upstream.finiteQPoch (a * q) q n‖ * ‖H435 a b q n‖ *
          ‖a‖ ^ n) * ‖1 - a ^ 2 * q ^ (4 * n + 2)‖) *
          ‖q‖ ^ (n * (5 * n + 1) / 2)) * ‖bTail b q n‖) *
          ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤
        (((K ^ n * (1 + ‖a‖ ^ 2)) * ‖q‖ ^ (n ^ 2)) * Cb) * Cq :=
    mul_le_mul h3 (hCq n) (norm_nonneg _) (by positivity)
  convert h4 using 1 <;> (try rfl)
  · ring
  · dsimp [D]
    ring

theorem rightCoreTerm_summable
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (rightCoreTerm a b q) := by
  let P : ℝ := 1 + ‖a‖ * ‖q‖
  let B : ℝ := ‖b‖ + ‖-(a ^ 2 * q ^ 2)‖
  let K : ℝ := P * B * ‖a‖
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hP0 hB0) (norm_nonneg a)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Cb, hCb0, hCb⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      (q ^ 2) hq2 ‖b‖ (norm_nonneg b)
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  let D : ℝ := Cb * Cq
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hfinite := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
    q q a ‖a‖ hq (norm_nonneg a) le_rfl n
  have hfinite' : ‖Upstream.finiteQPoch (a * q) q n‖ ≤ P ^ n := by
    simpa [P] using hfinite
  have hH0 := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
    b (-(a ^ 2 * q ^ 2)) (q ^ 2) hq2 n
  have hH : ‖H435 a b q n‖ ≤ B ^ n := by
    unfold H435
    simpa [B] using hH0
  have hcoef :
      ‖Upstream.finiteQPoch (a * q) q n‖ * ‖H435 a b q n‖ *
          ‖a‖ ^ n ≤ K ^ n := by
    calc
      _ ≤ P ^ n * B ^ n * ‖a‖ ^ n := by gcongr
      _ = K ^ n := by dsimp [K]; rw [mul_pow, mul_pow]
  have hexp : n ^ 2 ≤ n * (5 * n + 1) / 2 := by
    rw [sourceExponent437_eq]
    omega
  have hweight :
      ‖q ^ (n * (5 * n + 1) / 2)‖ ≤ ‖q ^ (n ^ 2)‖ := by
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  have htail : ‖bTail b q n‖ ≤ Cb := by
    rw [bTail_eq_denominatorTail]
    exact hCb (-b) (by simp) n
  unfold rightCoreTerm
  simp only [div_eq_mul_inv, norm_mul, norm_pow]
  have h1 :
      (‖Upstream.finiteQPoch (a * q) q n‖ * ‖H435 a b q n‖ *
          ‖a‖ ^ n) * ‖q‖ ^ (n * (5 * n + 1) / 2) ≤
        K ^ n * ‖q‖ ^ (n ^ 2) :=
    mul_le_mul hcoef (by simpa [norm_pow] using hweight)
      (by positivity) (by positivity)
  have h2 :
      ((‖Upstream.finiteQPoch (a * q) q n‖ * ‖H435 a b q n‖ *
          ‖a‖ ^ n) * ‖q‖ ^ (n * (5 * n + 1) / 2)) *
          ‖bTail b q n‖ ≤
        (K ^ n * ‖q‖ ^ (n ^ 2)) * Cb :=
    mul_le_mul h1 htail (norm_nonneg _) (by positivity)
  have h3 :
      (((‖Upstream.finiteQPoch (a * q) q n‖ * ‖H435 a b q n‖ *
          ‖a‖ ^ n) * ‖q‖ ^ (n * (5 * n + 1) / 2)) *
          ‖bTail b q n‖) * ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤
        ((K ^ n * ‖q‖ ^ (n ^ 2)) * Cb) * Cq :=
    mul_le_mul h2 (hCq n) (norm_nonneg _) (by positivity)
  convert h3 using 1 <;> (try rfl)
  dsimp [D]
  ring

theorem rightFirstPiece_summable
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (rightFirstPiece a b q) := by
  have hc := rightCoreTerm_summable a b q hq
  apply hc.norm.mul_left 2 |>.of_norm_bounded
  intro n
  have hf : ‖1 - q ^ n‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖q ^ n‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_pow]
        have := pow_le_one₀ (norm_nonneg q) hq.le (n := n)
        linarith
  unfold rightFirstPiece rightCoreTerm
  simp only [div_eq_mul_inv, norm_mul]
  calc
    _ = ‖Upstream.finiteQPoch (a * q) q n * H435 a b q n * a ^ n *
          q ^ (n * (5 * n + 1) / 2) * bTail b q n *
          (Upstream.finiteQPoch q q n)⁻¹‖ * ‖1 - q ^ n‖ := by
      simp only [norm_mul]
      ring
    _ ≤ ‖rightCoreTerm a b q n‖ * 2 := by
      unfold rightCoreTerm
      simp only [div_eq_mul_inv]
      gcongr
    _ = _ := by
      unfold rightCoreTerm
      simp only [div_eq_mul_inv, norm_mul]
      ring

theorem rightSecondPiece_summable
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (rightSecondPiece a b q) := by
  let M : ℝ := ‖a‖ * (1 + ‖a‖)
  have hc := rightCoreTerm_summable a b q hq
  apply hc.norm.mul_left M |>.of_norm_bounded
  intro n
  have hf :
      ‖a * q ^ (3 * n + 1) * (1 - a * q ^ (n + 1))‖ ≤ M := by
    have hq1 : ‖q‖ ^ (3 * n + 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg q) hq.le
    have hq2 : ‖q‖ ^ (n + 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg q) hq.le
    have hleft : ‖a‖ * ‖q‖ ^ (3 * n + 1) ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left hq1 (norm_nonneg a)
    have hright : ‖1 - a * q ^ (n + 1)‖ ≤ 1 + ‖a‖ * 1 := by
      calc
        _ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ (n + 1)‖ := norm_sub_le _ _
        _ ≤ 1 + ‖a‖ * 1 := by
          rw [norm_one, norm_mul, norm_pow]
          gcongr
    calc
      _ ≤ (‖a‖ * 1) * (1 + ‖a‖ * 1) := by
        rw [norm_mul, norm_mul, norm_pow]
        exact mul_le_mul hleft hright (norm_nonneg _) (by positivity)
      _ = M := by dsimp [M]; ring
  unfold rightSecondPiece rightCoreTerm
  simp only [div_eq_mul_inv, norm_mul]
  calc
    _ = ‖Upstream.finiteQPoch (a * q) q n * H435 a b q n * a ^ n *
          q ^ (n * (5 * n + 1) / 2) * bTail b q n *
          (Upstream.finiteQPoch q q n)⁻¹‖ *
        ‖a * q ^ (3 * n + 1) * (1 - a * q ^ (n + 1))‖ := by
      simp only [norm_mul]
      ring
    _ ≤ ‖rightCoreTerm a b q n‖ * M := by
      unfold rightCoreTerm
      simp only [div_eq_mul_inv]
      gcongr
    _ = _ := by
      unfold rightCoreTerm
      simp only [div_eq_mul_inv, norm_mul]
      ring

/-! ## The two series recurrences -/

theorem clearedLeftSeries_qdifference
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    clearedLeftSeries a b q =
      Entry_4_3_5.clearedLeftSeries a b q +
        a * q * (1 - a * q) *
          clearedLeftSeries (a * q) (b * q ^ 2) q := by
  have hL := clearedLeftTerm_summable a b q hq
  have hshift := clearedLeftTerm_summable (a * q) (b * q ^ 2) q hq
  have hscaled := hshift.mul_left (a * q * (1 - a * q))
  have h435 : Summable (Entry_4_3_5.clearedLeftTerm a b q) := by
    apply (hL.sub hscaled).congr
    intro n
    have hterm := clearedLeftTerm_qdifference a b q hq n
    linear_combination hterm
  unfold clearedLeftSeries Entry_4_3_5.clearedLeftSeries
  calc
    (∑' n : ℕ, clearedLeftTerm a b q n) =
        ∑' n : ℕ, (Entry_4_3_5.clearedLeftTerm a b q n +
          a * q * (1 - a * q) *
            clearedLeftTerm (a * q) (b * q ^ 2) q n) :=
      tsum_congr (clearedLeftTerm_qdifference a b q hq)
    _ = (∑' n : ℕ, Entry_4_3_5.clearedLeftTerm a b q n) +
        ∑' n : ℕ, a * q * (1 - a * q) *
          clearedLeftTerm (a * q) (b * q ^ 2) q n :=
      h435.tsum_add hscaled
    _ = (∑' n : ℕ, Entry_4_3_5.clearedLeftTerm a b q n) +
        a * q * (1 - a * q) *
          ∑' n : ℕ, clearedLeftTerm (a * q) (b * q ^ 2) q n := by
      rw [tsum_mul_left]

theorem clearedRightSeries_sub_435
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    clearedRightSeries a b q -
        Entry_4_3_5.clearedRightSeries a b q =
      a * q * (1 - a * q) *
        clearedRightSeries (a * q) (b * q ^ 2) q := by
  have hR := clearedRightTerm_summable a b q hq
  have hfirst := rightFirstPiece_summable a b q hq
  have hsecond := rightSecondPiece_summable a b q hq
  have hpieces := hfirst.add hsecond
  have h435 : Summable (Entry_4_3_5.clearedRightTerm a b q) := by
    apply (hR.sub hpieces).congr
    intro n
    have hterm := clearedRightTerm_sub_435 a b q n
    linear_combination hterm
  have hfirstTail :
      Summable (fun n : ℕ => rightFirstPiece a b q (n + 1)) := by
    simpa [Function.comp_def] using hfirst.comp_injective Nat.succ_injective
  unfold clearedRightSeries Entry_4_3_5.clearedRightSeries
  calc
    (∑' n : ℕ, clearedRightTerm a b q n) -
        ∑' n : ℕ, Entry_4_3_5.clearedRightTerm a b q n =
      ∑' n : ℕ, (clearedRightTerm a b q n -
        Entry_4_3_5.clearedRightTerm a b q n) :=
      (hR.tsum_sub h435).symm
    _ = ∑' n : ℕ,
        (rightFirstPiece a b q n + rightSecondPiece a b q n) :=
      tsum_congr (clearedRightTerm_sub_435 a b q)
    _ = (∑' n : ℕ, rightFirstPiece a b q n) +
        ∑' n : ℕ, rightSecondPiece a b q n :=
      hfirst.tsum_add hsecond
    _ = (∑' n : ℕ, rightFirstPiece a b q (n + 1)) +
        ∑' n : ℕ, rightSecondPiece a b q n := by
      rw [hfirst.tsum_eq_zero_add, rightFirstPiece_zero]
      simp
    _ = ∑' n : ℕ,
        (rightFirstPiece a b q (n + 1) + rightSecondPiece a b q n) :=
      (hfirstTail.tsum_add hsecond).symm
    _ = ∑' n : ℕ, a * q * (1 - a * q) *
        clearedRightTerm (a * q) (b * q ^ 2) q n :=
      tsum_congr (rightFirstPiece_succ_add_second a b q hq)
    _ = a * q * (1 - a * q) *
        ∑' n : ℕ, clearedRightTerm (a * q) (b * q ^ 2) q n := by
      rw [tsum_mul_left]

/-- Difference of the two corrected series. -/
noncomputable def clearedDefect (a b q : ℂ) : ℂ :=
  clearedLeftSeries a b q - clearedRightSeries a b q

/-- Entry 4.3.5 cancels the inhomogeneous part of both recurrences. -/
theorem clearedDefect_qdifference
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    clearedDefect a b q =
      a * q * (1 - a * q) *
        clearedDefect (a * q) (b * q ^ 2) q := by
  have hL := clearedLeftSeries_qdifference a b q hq
  have hR := clearedRightSeries_sub_435 a b q hq
  have h435 := entry435_cleared_identity a b q hq
  have hR' :
      clearedRightSeries a b q =
        Entry_4_3_5.clearedRightSeries a b q +
          a * q * (1 - a * q) *
            clearedRightSeries (a * q) (b * q ^ 2) q := by
    linear_combination hR
  unfold clearedDefect
  rw [hL, hR', h435]
  ring

end

end RNotes.PartII.Chapter04.Entry_4_3_7


