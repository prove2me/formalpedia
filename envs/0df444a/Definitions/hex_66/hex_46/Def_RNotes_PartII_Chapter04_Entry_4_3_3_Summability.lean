-- Prove2me | Definitions.hex_66.hex_46.Def_RNotes_PartII_Chapter04_Entry_4_3_3_Summability
-- name    : RNotes_PartII_Chapter04_Entry_4_3_3_Summability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:16:04.074283+00:00
-- url     : https://prove2.me/theorems/6646ec25-8781-5784-88fe-346d83e5d3d1
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_3_Summability
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_3_Summability` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_3_Summability of the rnote repository at ff7e780a.

import Definitions.hex_ed.hex_15.Def_RNotes_PartII_Chapter04_Entry_4_3_3_Finite
import Definitions.hex_b3.hex_b2.Def_RNotes_PartII_Chapter04_Entry_4_2_16
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RNotes.PartII.Chapter04.Entry_4_3_3

open RNotes

noncomputable section

/-- Squaring the base preserves the chapter disk. -/
private theorem norm_sq_lt_one_433 (q : ℂ) (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- The homogeneous numerator has only exponential growth in its length. -/
theorem norm_H433_le
    (a b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖H433 a b q n‖ ≤ (‖b‖ + ‖a * q‖) ^ n := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_433 q hq
  unfold H433
  have h :=
    RNotes.PartII.Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
      b (-a * q) (q ^ 2) hq2 n
  simpa [norm_mul] using h

/-- The Entry 4.3.3 Bailey coefficient, together with the exact outer
row-weight required by the reused Entry-4.3.1 double kernel, has a
square-decay majorant.  The only `b`-regularity needed is the genuine even
base-`q^2` denominator family. -/
theorem exists_entry433Alpha_weight_majorant
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : BEvenAdmissible b q) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ k : ℕ,
        ‖entry433Alpha a b q k‖ *
            (‖a‖ + ‖a * q‖) ^ k *
            ‖q ^ RNotesQseries.triangular k‖ ≤
          C * (K ^ k * ‖q ^ (k ^ 2)‖) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_433 q hq

  obtain ⟨Cv, hCv0, hCv⟩ :=
    Entry_4_2_16.exists_vwpContinuation_norm_bound
      (-a * q) (q ^ 2) hq2

  have hEuler2 :
      qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler2
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hCq 0)

  have hbInf :
      qPochhammerInfinity (-b * q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-b * q ^ 2) (q ^ 2) hq2 hb
  obtain ⟨Cb, hCb⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-b * q ^ 2) (q ^ 2) hq2 hbInf
  have hCb0 : 0 ≤ Cb :=
    (norm_nonneg
      (Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hCb 0)

  let B : ℝ := ‖b‖ + ‖a * q‖
  let W : ℝ := ‖a‖ + ‖a * q‖
  let A : ℝ := 1 + W
  let K : ℝ := (1 + B) * A
  let C : ℝ := Cv * Cq * Cb

  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have hW0 : 0 ≤ W := by
    dsimp [W]
    positivity
  have hA0 : 0 ≤ A := by
    dsimp [A]
    positivity
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (by linarith) hA0
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity

  have hB_le : B ≤ (1 + B) ^ 2 := by
    nlinarith [sq_nonneg B]
  have hW_le : W ≤ A := by
    dsimp [A]
    linarith
  have hW2A2 : W ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ hW0 hW_le 2
  have hbaseExp : B * W ^ 2 ≤ K ^ 2 := by
    calc
      B * W ^ 2 ≤ (1 + B) ^ 2 * A ^ 2 := by
        exact mul_le_mul hB_le hW2A2
          (sq_nonneg W) (sq_nonneg (1 + B))
      _ = K ^ 2 := by
        dsimp [K]
        ring

  refine ⟨C, K, hC0, hK0, ?_⟩
  intro k
  rcases Nat.even_or_odd' k with ⟨n, hk | hk⟩
  · rw [hk]

    have hH : ‖H433 a b q n‖ ≤ B ^ n := by
      simpa [B] using norm_H433_le a b q hq n

    have hAlpha :
        ‖entry433Alpha a b q (2 * n)‖ ≤
          C * (B ^ n * ‖q‖ ^ (2 * n ^ 2)) := by
      rw [entry433Alpha_even]
      unfold entry433EvenAlpha
      rw [div_eq_mul_inv, mul_inv]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul]

      have hVH :
          ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
                (-a * q) (q ^ 2) n‖ *
              ‖H433 a b q n‖ ≤
            Cv * B ^ n := by
        exact mul_le_mul (hCv n) hH (norm_nonneg _) hCv0

      have hVHQ :
          ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
                (-a * q) (q ^ 2) n‖ *
              ‖H433 a b q n‖ * ‖q‖ ^ (2 * n ^ 2) ≤
            Cv * B ^ n * ‖q‖ ^ (2 * n ^ 2) := by
        exact mul_le_mul_of_nonneg_right hVH
          (pow_nonneg (norm_nonneg q) (2 * n ^ 2))

      have hden :
          ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ *
              ‖(Upstream.finiteQPoch
                (-b * q ^ 2) (q ^ 2) n)⁻¹‖ ≤
            Cq * Cb := by
        exact mul_le_mul (hCq n) (hCb n)
          (norm_nonneg _) hCq0

      calc
        ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (-a * q) (q ^ 2) n‖ *
              ‖H433 a b q n‖ * ‖q‖ ^ (2 * n ^ 2) *
              (‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ *
                ‖(Upstream.finiteQPoch
                  (-b * q ^ 2) (q ^ 2) n)⁻¹‖) ≤
            (Cv * B ^ n * ‖q‖ ^ (2 * n ^ 2)) * (Cq * Cb) := by
          exact mul_le_mul hVHQ hden (by positivity) (by positivity)
        _ = C * (B ^ n * ‖q‖ ^ (2 * n ^ 2)) := by
          dsimp [C]
          ring

    have hbasePow :
        (B * W ^ 2) ^ n ≤ (K ^ 2) ^ n :=
      pow_le_pow_left₀
        (mul_nonneg hB0 (sq_nonneg W)) hbaseExp n

    have hExp :
        B ^ n * W ^ (2 * n) ≤ K ^ (2 * n) := by
      calc
        B ^ n * W ^ (2 * n) =
            (B * W ^ 2) ^ n := by
          rw [pow_mul, mul_pow]
        _ ≤ (K ^ 2) ^ n := hbasePow
        _ = K ^ (2 * n) := by
          rw [pow_mul]

    have htriLower :
        2 * n ^ 2 ≤ RNotesQseries.triangular (2 * n) := by
      have htri := RNotesQseries.two_mul_triangular (2 * n)
      nlinarith

    have hqtri :
        ‖q‖ ^ RNotesQseries.triangular (2 * n) ≤
          ‖q‖ ^ (2 * n ^ 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le htriLower

    have hqweight :
        ‖q‖ ^ (2 * n ^ 2) *
            ‖q ^ RNotesQseries.triangular (2 * n)‖ ≤
          ‖q ^ ((2 * n) ^ 2)‖ := by
      simp only [norm_pow]
      calc
        ‖q‖ ^ (2 * n ^ 2) *
              ‖q‖ ^ RNotesQseries.triangular (2 * n) ≤
            ‖q‖ ^ (2 * n ^ 2) * ‖q‖ ^ (2 * n ^ 2) :=
          mul_le_mul_of_nonneg_left hqtri
            (pow_nonneg (norm_nonneg q) (2 * n ^ 2))
        _ = ‖q‖ ^ ((2 * n) ^ 2) := by
          rw [← pow_add]
          congr 1
          ring

    calc
      ‖entry433Alpha a b q (2 * n)‖ * W ^ (2 * n) *
            ‖q ^ RNotesQseries.triangular (2 * n)‖ ≤
          (C * (B ^ n * ‖q‖ ^ (2 * n ^ 2))) *
            W ^ (2 * n) *
              ‖q ^ RNotesQseries.triangular (2 * n)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hAlpha
            (pow_nonneg hW0 (2 * n)))
          (norm_nonneg _)
      _ = C * (B ^ n * W ^ (2 * n)) *
            (‖q‖ ^ (2 * n ^ 2) *
              ‖q ^ RNotesQseries.triangular (2 * n)‖) := by
        ring
      _ ≤ C * K ^ (2 * n) * ‖q ^ ((2 * n) ^ 2)‖ := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hExp hC0)
          hqweight (by positivity) (by positivity)
      _ = C * (K ^ (2 * n) * ‖q ^ ((2 * n) ^ 2)‖) := by
        ring

  · rw [hk, entry433Alpha_odd]
    simp only [norm_zero, zero_mul]
    exact mul_nonneg hC0
      (mul_nonneg (pow_nonneg hK0 (2 * n + 1)) (norm_nonneg _))
/-- Exact outer-row summability required by
`Entry_4_3_1.entry431DoubleTerm_summable_of_rowWeight` after the homogeneous
specialization `(aH,bH)=(-a,a)`.  No raw odd `b` exclusions are needed. -/
theorem entry433Alpha_rowWeight_summable
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : BEvenAdmissible b q) :
    Summable
      (fun k : ℕ =>
        ‖entry433Alpha a b q k‖ *
          (‖a‖ + ‖a * q‖) ^ k *
          ‖q ^ RNotesQseries.triangular k‖) := by
  obtain ⟨C, K, hC0, hK0, hbound⟩ :=
    exists_entry433Alpha_weight_majorant a b q hq hb
  have hmajor :
      Summable
        (fun k : ℕ => C * (K ^ k * ‖q ^ (k ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left C
  exact Summable.of_nonneg_of_le
    (fun k => by positivity) hbound hmajor


end

end RNotes.PartII.Chapter04.Entry_4_3_3


