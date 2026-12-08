-- Prove2me | solution 1 for MindUpload.DriftBands.exactAdditiveEffectInterval
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:53:14.545878+00:00
-- url     : https://prove2.me/submissions/59ba4acc-6dec-4117-b76e-b3af819c7ec4

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

open scoped NNReal

def adjusted (s : Bool) (y a : ℝ) : ℝ :=
  y - if s then a else 0

theorem solution
    {I : Type*} (time score : I → ℝ) (arm : I → Bool) (K : ℝ≥0) (a : ℝ) :
    (∃ b : ℝ → ℝ, LipschitzWith K b ∧
      ∀ i, b (time i) = adjusted (arm i) (score i) a) ↔
    (∀ i j, arm i = arm j →
      |score i - score j| ≤ (K : ℝ) * |time i - time j|) ∧
    (∀ i j, arm i = true → arm j = false →
      score i - score j - (K : ℝ) * |time i - time j| ≤ a ∧
      a ≤ score i - score j + (K : ℝ) * |time i - time j|) := by
  constructor
  · -- Necessity: a Lipschitz baseline restricts pairwise differences.
    rintro ⟨b, hb, hbi⟩
    have hdist : ∀ i j,
        |adjusted (arm i) (score i) a - adjusted (arm j) (score j) a|
          ≤ (K : ℝ) * |time i - time j| := by
      intro i j
      have h := hb.dist_le_mul (time i) (time j)
      rw [hbi i, hbi j, Real.dist_eq, Real.dist_eq] at h
      exact h
    refine ⟨fun i j hij => ?_, fun i j hi hj => ?_⟩
    · have h := hdist i j
      cases hi : arm i <;> cases hj : arm j
      · simpa [adjusted, hi, hj] using h
      · simp [hi, hj] at hij
      · simp [hi, hj] at hij
      · have h' : adjusted (arm i) (score i) a - adjusted (arm j) (score j) a
            = score i - score j := by simp [adjusted, hi, hj]
        rw [h'] at h
        exact h
    · have h := hdist i j
      simp only [adjusted, hi, hj] at h
      simp at h
      rw [abs_le] at h
      constructor <;> linarith [h.1, h.2]
  · -- Sufficiency: the adjusted values are pairwise K-Lipschitz, hence extend.
    rintro ⟨h1, h2⟩
    have key : ∀ i j,
        |adjusted (arm i) (score i) a - adjusted (arm j) (score j) a|
          ≤ (K : ℝ) * |time i - time j| := by
      intro i j
      cases hi : arm i <;> cases hj : arm j
      · -- both control
        have h := h1 i j (by simp [hi, hj])
        simpa [adjusted, hi, hj] using h
      · -- i control, j treated: use the cross condition with roles swapped
        have hc := h2 j i hj hi
        simp only [adjusted]
        simp only [Bool.false_eq_true, if_false, if_true, sub_zero]
        rw [abs_sub_comm (score i) (score j - a), abs_sub_comm (time i) (time j),
          abs_le]
        constructor <;> linarith [hc.1, hc.2]
      · -- i treated, j control
        have hc := h2 i j hi hj
        simp only [adjusted]
        simp only [Bool.false_eq_true, if_false, if_true, sub_zero]
        rw [abs_le]
        constructor <;> linarith [hc.1, hc.2]
      · -- both treated
        have h := h1 i j (by simp [hi, hj])
        simpa [adjusted, hi, hj] using h
    -- Adjusted values at equal times coincide.
    have htim : ∀ i j, time i = time j →
        adjusted (arm i) (score i) a = adjusted (arm j) (score j) a := by
      intro i j ht
      have hle := key i j
      rw [ht, sub_self, abs_zero, mul_zero] at hle
      have hzero : adjusted (arm i) (score i) a - adjusted (arm j) (score j) a = 0 :=
        abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      exact sub_eq_zero.mp hzero
    -- Define the partial baseline on the range of `time` by choosing a representative.
    classical
    let f : ℝ → ℝ := fun x =>
      if h : ∃ i, time i = x then
        adjusted (arm (Classical.choose h)) (score (Classical.choose h)) a
      else 0
    have hf_apply : ∀ i, f (time i) = adjusted (arm i) (score i) a := by
      intro i
      have hex : ∃ j, time j = time i := ⟨i, rfl⟩
      have hspec := Classical.choose_spec hex
      have hfi : f (time i)
          = adjusted (arm (Classical.choose hex)) (score (Classical.choose hex)) a :=
        dif_pos hex
      rw [hfi]
      exact htim _ i hspec
    have hLip : LipschitzOnWith K f (Set.range time) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rw [hf_apply i, hf_apply j, Real.dist_eq, Real.dist_eq]
      exact key i j
    obtain ⟨b, hb, hEq⟩ := hLip.extend_real
    refine ⟨b, hb, fun i => ?_⟩
    have h := hEq (Set.mem_range_self i)
    rw [hf_apply i] at h
    exact h.symm
