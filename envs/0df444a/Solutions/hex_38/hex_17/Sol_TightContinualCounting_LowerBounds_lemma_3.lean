-- Prove2me | solution 1 for TightContinualCounting.LowerBounds.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:28:37.278964+00:00
-- url     : https://prove2.me/submissions/9c5edc3f-9381-47bc-a963-ea8e395dfae7

import Mathlib
import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP
import Definitions.hex_94.hex_f9.Def_TightContinualCounting_LowerBounds_parameters

open MeasureTheory
open scoped ENNReal
open TightContinualCounting.LowerBounds

lemma lemma3_groupDelta_succ (ε δ : ℝ) (k : ℕ) :
    groupDelta ε δ (k + 1) = Real.exp ε * groupDelta ε δ k + δ := by
  unfold groupDelta
  rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [add_mul, one_mul, Real.exp_add]; ring

lemma lemma3_groupDelta_nonneg (ε δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) : 0 ≤ groupDelta ε δ k :=
  mul_nonneg hδ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma lemma3_hamming_update {n : ℕ} (x x' : Fin n → Bool) (i : Fin n) (hi : x i ≠ x' i) :
    hamming x (Function.update x i (x' i)) ≤ 1 ∧
      hamming (Function.update x i (x' i)) x' + 1 = hamming x x' := by
  constructor
  · unfold hamming
    calc _ ≤ ({i} : Finset (Fin n)).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_contra h
          simp only [Finset.mem_singleton] at h
          exact hj (by rw [Function.update_of_ne h])
      _ = 1 := Finset.card_singleton i
  · unfold hamming
    have : (Finset.univ.filter fun j => x j ≠ x' j) =
        insert i (Finset.univ.filter fun j => Function.update x i (x' i) j ≠ x' j) := by
      ext j
      by_cases h : j = i
      · subst h; simp [hi]
      · simp [h]
    rw [this, Finset.card_insert_of_notMem (by simp)]

theorem solution {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (M : (Fin n → Bool) → Measure Y) (hM : ∀ x, IsProbabilityMeasure (M x))
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hDP : ContinualCounting.IsApproxDP (fun x x' => hamming x x' ≤ 1) M ε δ)
    (k : ℕ) (x x' : Fin n → Bool) (hk : hamming x x' ≤ k)
    (S : Set Y) (hS : MeasurableSet S) :
    M x S ≤ ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * M x' S +
      ENNReal.ofReal (groupDelta ε δ k) := by
  induction k generalizing x with
  | zero =>
    have hx : x = x' := by
      funext j
      by_contra h
      have : 0 < hamming x x' :=
        Finset.card_pos.mpr ⟨j, by simp [h]⟩
      omega
    subst hx
    simp [groupDelta]
  | succ k ih =>
    by_cases hle : hamming x x' ≤ k
    · refine (ih x hle).trans (add_le_add (by gcongr; nlinarith) ?_)
      · apply ENNReal.ofReal_le_ofReal
        rw [lemma3_groupDelta_succ]
        have := lemma3_groupDelta_nonneg ε δ hδ k
        nlinarith [Real.add_one_le_exp ε]
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ x' i := by
        by_contra h
        push Not at h
        have : hamming x x' = 0 := by simp [hamming, h]
        omega
      obtain ⟨h1, h2⟩ := lemma3_hamming_update x x' i hi
      set z := Function.update x i (x' i)
      have hz := ih z (by omega)
      have hstep := hDP x z h1 S hS
      have hgd := lemma3_groupDelta_nonneg ε δ hδ k
      calc M x S ≤ ENNReal.ofReal (Real.exp ε) * M z S + ENNReal.ofReal δ := hstep
        _ ≤ ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * M x' S +
              ENNReal.ofReal (groupDelta ε δ k)) + ENNReal.ofReal δ := by gcongr
        _ = ENNReal.ofReal (Real.exp (((k + 1 : ℕ) : ℝ) * ε)) * M x' S +
              ENNReal.ofReal (groupDelta ε δ (k + 1)) := by
          rw [lemma3_groupDelta_succ, ENNReal.ofReal_add (by positivity) hδ,
            ENNReal.ofReal_mul (Real.exp_pos _).le, mul_add, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_assoc]
          congr 3
          congr 1; push_cast; ring
