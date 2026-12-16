-- Prove2me | Definitions.hex_0f.hex_5c.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Summability
-- name    : RNotes_PartII_Chapter04_Entry_4_3_5_Summability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:16:47.383128+00:00
-- url     : https://prove2.me/theorems/0f5c53b7-a93f-554b-93ff-70d82c2d9aa6
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_5_Summability
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_5_Summability` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_5_Summability of the rnote repository at ff7e780a.

import Definitions.hex_f9.hex_3c.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Finite
import Definitions.hex_b3.hex_b2.Def_RNotes_PartII_Chapter04_Entry_4_2_16
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.5: square-decay bound for the limiting Bailey rows

The finite Bailey coefficient already contains `q^(k^2)`.  Uniform bounds
for the very-well-poised continuation and inverse Euler prefixes therefore
leave only exponential parameter growth, which is absorbed into `K^k`.
This is the sole Entry-specific analytic estimate needed by the generic
homogeneous limiting-Bailey theorem.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_5

open RNotes

noncomputable section

/-- The Entry 4.3.5 alpha coefficient with the exact outer row weight of the
specialization `(aH,bH,Q)=(a^2,-b,q^2)` has a square-decay majorant. -/
theorem exists_entry435Alpha_weight_majorant
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ k : ℕ,
        ‖entry435AlphaCore (a * q) q k‖ *
            (‖b‖ + ‖a ^ 2 * q ^ 2‖) ^ k *
            ‖(q ^ 2) ^ RNotesQseries.triangular k‖ ≤
          C * (K ^ k * ‖q ^ (k ^ 2)‖) := by
  obtain ⟨Cv, hCv0, hCv⟩ :=
    Entry_4_2_16.exists_vwpContinuation_norm_bound (a * q) q hq
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  let B : ℝ := ‖b‖ + ‖a ^ 2 * q ^ 2‖
  let K : ℝ := ‖a * q‖ * B
  let C : ℝ := Cv * Cq
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, K, hC0, hK0, ?_⟩
  intro k
  have hVC :
      ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) q k‖ *
          ‖(Upstream.finiteQPoch q q k)⁻¹‖ ≤ C := by
    exact (mul_le_mul (hCv k) (hCq k) (norm_nonneg _) hCv0)
  have hpair : k ^ 2 ≤ pairExponent k := by
    unfold pairExponent
    omega
  have hqpair : ‖q‖ ^ pairExponent k ≤ ‖q‖ ^ (k ^ 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hpair
  have hq2 : ‖q ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have htail :
      ‖q ^ 2‖ ^ RNotesQseries.triangular k ≤ 1 := by
    exact pow_le_one₀ (norm_nonneg (q ^ 2)) hq2
  have hdecay :
      ‖q‖ ^ pairExponent k *
          ‖(q ^ 2) ^ RNotesQseries.triangular k‖ ≤
        ‖q ^ (k ^ 2)‖ := by
    calc
      ‖q‖ ^ pairExponent k *
            ‖(q ^ 2) ^ RNotesQseries.triangular k‖ =
          ‖q‖ ^ pairExponent k *
            ‖q ^ 2‖ ^ RNotesQseries.triangular k := by
        rw [norm_pow]
      _ ≤
          ‖q‖ ^ pairExponent k * 1 :=
        mul_le_mul_of_nonneg_left htail
          (pow_nonneg (norm_nonneg q) (pairExponent k))
      _ ≤ ‖q‖ ^ (k ^ 2) := by simpa using hqpair
      _ = ‖q ^ (k ^ 2)‖ := by rw [norm_pow]
  have hnormAlpha :
      ‖entry435AlphaCore (a * q) q k‖ =
        ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) q k‖ * ‖a * q‖ ^ k * ‖q‖ ^ pairExponent k *
          ‖(Upstream.finiteQPoch q q k)⁻¹‖ := by
    unfold entry435AlphaCore
    simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_inv, norm_neg,
      norm_one, one_pow]
    ring
  rw [hnormAlpha]
  change
    ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (a * q) q k‖ * ‖a * q‖ ^ k * ‖q‖ ^ pairExponent k *
            ‖(Upstream.finiteQPoch q q k)⁻¹‖ * B ^ k *
            ‖(q ^ 2) ^ RNotesQseries.triangular k‖ ≤
      C * (K ^ k * ‖q ^ (k ^ 2)‖)
  calc
    ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (a * q) q k‖ * ‖a * q‖ ^ k * ‖q‖ ^ pairExponent k *
            ‖(Upstream.finiteQPoch q q k)⁻¹‖ * B ^ k *
            ‖(q ^ 2) ^ RNotesQseries.triangular k‖ =
        (‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) q k‖ *
            ‖(Upstream.finiteQPoch q q k)⁻¹‖) *
          (‖a * q‖ ^ k * B ^ k) *
          (‖q‖ ^ pairExponent k *
            ‖(q ^ 2) ^ RNotesQseries.triangular k‖) := by ring
    _ ≤ C * K ^ k * ‖q ^ (k ^ 2)‖ := by
      exact mul_le_mul
        (mul_le_mul hVC
          (by
            dsimp [K]
            rw [mul_pow])
          (by positivity) hC0)
        hdecay (by positivity) (by positivity)
    _ = C * (K ^ k * ‖q ^ (k ^ 2)‖) := by ring

/-- Absolute summability of the exact outer row weight consumed by
`Entry_4_3_1.entry431DoubleTerm_summable_of_rowWeight`. -/
theorem entry435Alpha_rowWeight_summable
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable
      (fun k : ℕ =>
        ‖entry435AlphaCore (a * q) q k‖ *
          (‖b‖ + ‖a ^ 2 * q ^ 2‖) ^ k *
          ‖(q ^ 2) ^ RNotesQseries.triangular k‖) := by
  obtain ⟨C, K, hC0, hK0, hbound⟩ :=
    exists_entry435Alpha_weight_majorant a b q hq
  have hmajor :
      Summable (fun k : ℕ => C * (K ^ k * ‖q ^ (k ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left C
  exact Summable.of_nonneg_of_le (fun k => by positivity) hbound hmajor

end

end RNotes.PartII.Chapter04.Entry_4_3_5


