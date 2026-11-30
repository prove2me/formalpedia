-- Prove2me | solution 1 for BlockCycleRotation.psiBuf_antitone
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-09-05T12:07:05.236172+00:00
-- url     : https://prove2.me/submissions/4b1a927a-8ee8-4d74-8177-b09c098a7a36

import Definitions.hex_5c.hex_2c.Def_BlockCycleRotation_Algorithm
import Definitions.hex_42.hex_db.Def_BlockCycleRotation_Buffer
import Definitions.hex_a6.hex_b5.Def_BlockCycleRotation_Continuant
import Definitions.hex_ac.hex_e9.Def_BlockCycleRotation_Euclid
import Definitions.hex_62.hex_3c.Def_BlockCycleRotation_ExpSum
import Definitions.hex_a7.hex_e4.Def_BlockCycleRotation_Theorem10
import Theorems.hex_ea.hex_89.Thm_BlockCycleRotation_Outt_le
import Mathlib

open Finset Filter Topology Real MeasureTheory BoxIntegral
open scoped ENNReal

namespace BlockCycleRotation

@[simp]
theorem remSum_zero (n : ℕ) : remSum n 0 = 0 := by
  rw [remSum]; simp

@[simp]
theorem norm_e (θ : ℝ) : ‖e θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

@[simp]
theorem norm_e_pow (θ : ℝ) (n : ℕ) : ‖e θ ^ n‖ = 1 := by
  rw [norm_pow, norm_e, one_pow]

@[simp]
theorem cost_zero (n : ℕ) : cost n 0 = 0 := by
  rw [cost]; simp

@[simp]
theorem finalSeg_zero (n : ℕ) : finalSeg n 0 = n := by
  rw [finalSeg]; simp

@[simp]
theorem e_zero : e 0 = 1 := by simp [e]

@[simp] theorem K_nil : K [] = 1 := rfl

@[simp] theorem K_singleton (c : ℕ) : K [c] = c := rfl

@[simp] theorem cf_zero (a : ℕ) : cf a 0 = [] := by rw [cf]; simp

theorem Inn_nonneg (x : ℝ) : 0 ≤ Inn x := by
  unfold Inn
  split_ifs
  · exact le_refl 0
  · have h1 : (0 : ℝ) ≤ Int.fract (1 / x) := Int.fract_nonneg _
    positivity

/-- **`In` maps into `[0,1/2)`.**  Since `{1/x} < 1`, `{1/x}/(1+{1/x}) < 1/2`. -/
theorem Inn_lt_half (x : ℝ) : Inn x < 1 / 2 := by
  unfold Inn
  split_ifs
  · norm_num
  · have h1 : (0 : ℝ) ≤ Int.fract (1 / x) := Int.fract_nonneg _
    have h2 : Int.fract (1 / x) < 1 := Int.fract_lt_one _
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem Outt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Outt x := by
  unfold Outt
  split_ifs
  · exact le_refl 0
  · have h1 : (0 : ℝ) ≤ Int.fract (1 / x) := Int.fract_nonneg _
    positivity

theorem iterate_Inn_mem {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (i : ℕ) :
    0 ≤ Inn^[i] x ∧ Inn^[i] x ≤ 1 / 2 := by
  cases i with
  | zero => exact ⟨hx0, hx⟩
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact ⟨Inn_nonneg _, le_of_lt (Inn_lt_half _)⟩

theorem prod_Outt_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (i : ℕ) :
    (0 ≤ ∏ m ∈ Finset.range i, Outt (Inn^[m] x))
      ∧ (∏ m ∈ Finset.range i, Outt (Inn^[m] x)) ≤ (2 / 3) ^ i := by
  constructor
  · refine Finset.prod_nonneg fun m _ => Outt_nonneg (iterate_Inn_mem hx0 hx m).1
  · calc (∏ m ∈ Finset.range i, Outt (Inn^[m] x))
        ≤ ∏ _m ∈ Finset.range i, (2 / 3 : ℝ) := by
          refine Finset.prod_le_prod (fun m _ => Outt_nonneg (iterate_Inn_mem hx0 hx m).1)
            (fun m _ => Outt_le (iterate_Inn_mem hx0 hx m).1 (iterate_Inn_mem hx0 hx m).2)
      _ = (2 / 3 : ℝ) ^ i := by rw [Finset.prod_const, Finset.card_range]

theorem seg_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (i : ℕ) : 0 ≤ seg x i := by
  unfold seg
  exact mul_nonneg (prod_Outt_le hx0 hx i).1 (iterate_Inn_mem hx0 hx i).1

theorem seg_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (i : ℕ) :
    seg x i ≤ (2 / 3 : ℝ) ^ i * (1 / 2) := by
  unfold seg
  obtain ⟨hp0, hp⟩ := prod_Outt_le hx0 hx i
  obtain ⟨hi0, hi⟩ := iterate_Inn_mem hx0 hx i
  have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ i := by positivity
  nlinarith

theorem exists_seg_le {β x : ℝ} (hβ : 0 < β) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    ∃ i, seg x i ≤ β := by
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 2 * β by linarith)
    (show (2 / 3 : ℝ) < 1 by norm_num)
  exact ⟨i, le_of_lt (lt_of_le_of_lt (seg_le hx0 hx i) (by linarith))⟩

theorem seg_bufDepth_le {β x : ℝ} (h : ∃ i, seg x i ≤ β) : seg x (bufDepth β x) ≤ β :=
  Nat.sInf_mem h

@[simp]
theorem costB_zero (n b : ℕ) : costB n 0 b = 0 := by rw [costB]; simp

end BlockCycleRotation

open BlockCycleRotation in
/-- **Monotone in the buffer size** (the corollary's first item). -/
theorem solution {β₁ β₂ x : ℝ} (h12 : β₁ ≤ β₂) (hβ : 0 < β₁) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / 2) : psiBuf β₂ x ≤ psiBuf β₁ x:= by
  have hex1 : ∃ i, seg x i ≤ β₁ := exists_seg_le hβ hx0 hx
  have hT : bufDepth β₂ x ≤ bufDepth β₁ x :=
    Nat.sInf_le (le_trans (seg_bufDepth_le hex1) h12)
  rcases eq_or_lt_of_le hT with heq | hlt
  · rw [psiBuf, psiBuf, heq]
  · rw [psiBuf, psiBuf]
    have hsplit : ∑ i ∈ Finset.range (bufDepth β₁ x), seg x i
        = (∑ i ∈ Finset.range (bufDepth β₂ x), seg x i)
          + ∑ i ∈ Finset.Ico (bufDepth β₂ x) (bufDepth β₁ x), seg x i := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) hT]
    have hmem : bufDepth β₂ x ∈ Finset.Ico (bufDepth β₂ x) (bufDepth β₁ x) :=
      Finset.mem_Ico.2 ⟨le_refl _, hlt⟩
    have hone : seg x (bufDepth β₂ x)
        ≤ ∑ i ∈ Finset.Ico (bufDepth β₂ x) (bufDepth β₁ x), seg x i :=
      Finset.single_le_sum (fun i _ => seg_nonneg hx0 hx i) hmem
    have h1 := seg_nonneg hx0 hx (bufDepth β₁ x)
    have h2 := seg_nonneg hx0 hx (bufDepth β₂ x)
    rw [hsplit]
    linarith
