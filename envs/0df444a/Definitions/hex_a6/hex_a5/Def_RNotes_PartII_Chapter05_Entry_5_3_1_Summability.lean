-- Prove2me | Definitions.hex_a6.hex_a5.Def_RNotes_PartII_Chapter05_Entry_5_3_1_Summability
-- name    : RNotes_PartII_Chapter05_Entry_5_3_1_Summability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:19:09.050567+00:00
-- url     : https://prove2.me/theorems/a6a5071a-9bbc-582a-b6fd-a1a1b2e14e1f
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_1_Summability
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_1_Summability` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_1_Summability of the rnote repository at 10f18208.

import Definitions.hex_fc.hex_1e.Def_RNotes_PartII_Chapter05_Entry_5_3_1_Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 5.3.1: summability certificates

This file supplies the source-neutral absolute-convergence premise needed to
specialize the homogeneous limiting Bailey theorem.  The source parameter is
unrestricted in norm: its exponential growth is absorbed by square decay.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_1

open RNotes

noncomputable section

/-- A convenient exponential envelope for the two Laurent monomials in the
source alpha sequence. -/
noncomputable def alphaGrowth (a : ℂ) : ℝ :=
  1 + ‖a‖ + ‖a⁻¹‖

theorem alphaGrowth_nonneg (a : ℂ) : 0 ≤ alphaGrowth a := by
  unfold alphaGrowth
  positivity

theorem norm_sourceAlpha_le (a q : ℂ) (n : ℕ) :
    ‖sourceAlpha a q n‖ ≤
      2 * (alphaGrowth a ^ n * ‖q ^ (n ^ 2)‖) := by
  cases n with
  | zero =>
      simp [alphaGrowth]
  | succ n =>
      have ha : ‖a‖ ≤ alphaGrowth a := by
        unfold alphaGrowth
        nlinarith [norm_nonneg a, norm_nonneg a⁻¹]
      have hai : ‖a⁻¹‖ ≤ alphaGrowth a := by
        unfold alphaGrowth
        nlinarith [norm_nonneg a, norm_nonneg a⁻¹]
      have hpowA := pow_le_pow_left₀ (norm_nonneg a) ha (n + 1)
      have hpowI := pow_le_pow_left₀ (norm_nonneg a⁻¹) hai (n + 1)
      rw [sourceAlpha_succ, norm_mul]
      calc
        ‖a ^ (n + 1) + a⁻¹ ^ (n + 1)‖ * ‖q ^ ((n + 1) ^ 2)‖ ≤
            (‖a‖ ^ (n + 1) + ‖a⁻¹‖ ^ (n + 1)) *
              ‖q ^ ((n + 1) ^ 2)‖ := by
          gcongr
          simpa only [norm_pow] using
            norm_add_le (a ^ (n + 1)) (a⁻¹ ^ (n + 1))
        _ ≤
            (alphaGrowth a ^ (n + 1) + alphaGrowth a ^ (n + 1)) *
              ‖q ^ ((n + 1) ^ 2)‖ := by gcongr
        _ = 2 * (alphaGrowth a ^ (n + 1) * ‖q ^ ((n + 1) ^ 2)‖) := by ring

/-- The outer alpha row-weight required by the generic homogeneous limiting
Bailey theorem, after the specialization `A=(q²)⁻¹`, `b=0`, `Q=q²`. -/
theorem sourceAlpha_rowWeight_summable
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable
      (fun k : ℕ =>
        ‖sourceAlpha a q k‖ *
          (‖(0 : ℂ)‖ + ‖(q ^ 2)⁻¹ * (q ^ 2)‖) ^ k *
          ‖(q ^ 2) ^ RNotesQseries.triangular k‖) := by
  have hbase :
      Summable
        (fun k : ℕ =>
          2 * (alphaGrowth a ^ k * ‖q ^ (k ^ 2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square
      (alphaGrowth a) q (alphaGrowth_nonneg a) hq).mul_left 2
  apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hbase
  have hunit : (q ^ 2)⁻¹ * (q ^ 2) = (1 : ℂ) := by
    exact inv_mul_cancel₀ (pow_ne_zero 2 hq0)
  rw [hunit]
  simp only [norm_zero, norm_one, zero_add, one_pow, mul_one]
  have htri : ‖(q ^ 2) ^ RNotesQseries.triangular k‖ ≤ 1 := by
    rw [norm_pow]
    have hq2 : ‖q ^ 2‖ ≤ 1 :=
      (RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q hq).le
    exact pow_le_one₀ (norm_nonneg (q ^ 2)) hq2
  exact (mul_le_of_le_one_right (norm_nonneg (sourceAlpha a q k)) htri).trans
    (norm_sourceAlpha_le a q k)

/-- The alpha side of the specialized limiting Bailey identity is absolutely
summable. -/
theorem sourceAlpha_weighted_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => sourceAlpha a q n * (q ^ 2) ^ (n ^ 2)) := by
  have hbase :
      Summable
        (fun n : ℕ =>
          2 * (alphaGrowth a ^ n * ‖q ^ (n ^ 2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square
      (alphaGrowth a) q (alphaGrowth_nonneg a) hq).mul_left 2
  apply hbase.of_norm_bounded
  intro n
  rw [norm_mul]
  have hweight : ‖(q ^ 2) ^ (n ^ 2)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg (q ^ 2))
      (RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q hq).le
  exact (mul_le_of_le_one_right (norm_nonneg (sourceAlpha a q n)) hweight).trans
    (norm_sourceAlpha_le a q n)

/-- The literal beta side is absolutely summable on the chapter disk. -/
theorem sourceBeta_weighted_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => sourceBeta a q n * (q ^ 2) ^ (n ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q hq
  obtain ⟨Ca, hCa⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-a * q) (q ^ 2) hq2
  obtain ⟨Cb, hCb⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-q / a) (q ^ 2) hq2
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Ci, hCi⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler
  let D : ℝ := Ca * Cb * Ci
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hCi0 : 0 ≤ Ci := (norm_nonneg _).trans (hCi 0)
  have hmajor : Summable (fun n : ℕ => D * (1 ^ n * ‖q ^ (2 * n ^ 2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_doubleSquare
      1 q (by norm_num) hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  rw [sourceBeta, div_eq_mul_inv, norm_mul, norm_mul, norm_mul]
  have hpow : ‖(q ^ 2) ^ (n ^ 2)‖ = ‖q ^ (2 * n ^ 2)‖ := by
    rw [show (q ^ 2) ^ (n ^ 2) = q ^ (2 * n ^ 2) by rw [← pow_mul]]
  rw [hpow, one_pow, one_mul]
  have hab := mul_le_mul (hCa n) (hCb n) (norm_nonneg _) hCa0
  have habi := mul_le_mul hab (hCi (2 * n)) (norm_nonneg _) (mul_nonneg hCa0 hCb0)
  calc
    ‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch (-q / a) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n))⁻¹‖ *
          ‖q ^ (2 * n ^ 2)‖ ≤
        (Ca * Cb * Ci) * ‖q ^ (2 * n ^ 2)‖ :=
      mul_le_mul_of_nonneg_right habi (norm_nonneg _)
    _ = D * ‖q ^ (2 * n ^ 2)‖ := by rfl

/-- Absolute summability of the exact double kernel consumed by the generic
homogeneous limiting Bailey theorem. -/
theorem sourceAlpha_doubleTerm_summable
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable
      (Function.uncurry
        (RNotes.PartII.Chapter04.Entry_4_3_1.entry431DoubleTerm
          (q ^ 2)⁻¹ 0 (q ^ 2) (sourceAlpha a q))) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q hq
  have hparam : (q ^ 2)⁻¹ * (q ^ 2) ^ 2 = q ^ 2 := by
    field_simp [hq0]
  apply RNotes.PartII.Chapter04.Entry_4_3_1.entry431DoubleTerm_summable_of_rowWeight
    (q ^ 2)⁻¹ 0 (q ^ 2) (sourceAlpha a q) hq2
  · intro n
    rw [hparam]
    exact finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  · exact sourceAlpha_rowWeight_summable a q hq hq0

end

end RNotes.PartII.Chapter05.Entry_5_3_1


