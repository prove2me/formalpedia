-- Prove2me | solution 1 for FoundationsRL.E2DStructured.finite_convex_alternative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:23:43.789304+00:00
-- url     : https://prove2.me/submissions/8226ff4d-4930-41d6-8f6d-cebf6fde0ec7

import Mathlib

theorem solution {ι X : Type*} [Fintype ι] [Nonempty X]
    (mix : ℝ → X → X → X) (φ : ι → X → ℝ)
    (hφ : ∀ i x y (t : ℝ), 0 ≤ t → t ≤ 1 → φ i (mix t x y) ≤ t * φ i x + (1 - t) * φ i y)
    (c : ℝ) (h : ∀ ν : ι → ℝ, (∀ i, 0 ≤ ν i) → ∑ i, ν i = 1 → ∃ x, ∑ i, ν i * φ i x < c) :
    ∃ x, ∀ i, φ i x < c := by
  classical
  by_contra hcon
  push Not at hcon
  set V : Set (ι → ℝ) := {v | ∃ x, ∀ i, φ i x < v i} with hV
  have hVopen : IsOpen V := by
    have e : V = ⋃ x, ⋂ i, {v : ι → ℝ | φ i x < v i} := by
      ext v; simp [V]
    rw [e]
    exact isOpen_iUnion fun x => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)
  have hVconv : Convex ℝ V := by
    intro u hu v hv a b ha hb hab
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hv
    have hb' : b = 1 - a := by linarith
    subst hb'
    refine ⟨mix a x y, fun i => ?_⟩
    have h1 := hφ i x y a ha (by linarith)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : a * φ i x + (1 - a) * φ i y < a * u i + (1 - a) * v i := by
      rcases ha.eq_or_lt with h0 | h0
      · subst h0; simp only [zero_mul, zero_add, sub_zero, one_mul]; exact hy i
      · have := mul_lt_mul_of_pos_left (hx i) h0
        have := mul_le_mul_of_nonneg_left (hy i).le hb
        linarith
    linarith
  have hc : (fun _ => c) ∉ V := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := hcon x
    linarith [hx i]
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hVconv hVopen hc
  set m : ι → ℝ := fun i => L (fun j => if i = j then 1 else 0) with hmdef
  have hLsum : ∀ a : ι → ℝ, L a = ∑ i, a i * m i := by
    intro a
    have := (L.toLinearMap).pi_apply_eq_sum_univ a
    simpa [smul_eq_mul, m] using this
  obtain ⟨x0⟩ := ‹Nonempty X›
  set a0 : ι → ℝ := fun i => φ i x0 + 1 with ha0
  have ha0V : a0 ∈ V := ⟨x0, fun i => by simp [a0]⟩
  have hLa0 := hL a0 ha0V
  -- m i ≤ 0
  have hmle : ∀ j, m j ≤ 0 := by
    intro j
    by_contra hj
    push Not at hj
    set s : ℝ := (L (fun _ => c) - L a0) / m j with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hj.le
    set a : ι → ℝ := fun k => a0 k + s * (if j = k then 1 else 0) with ha
    have haV : a ∈ V := ⟨x0, fun k => by
      have : 0 ≤ s * (if j = k then (1:ℝ) else 0) := mul_nonneg hs0 (by split_ifs <;> norm_num)
      simp only [a, a0]; linarith⟩
    have hLa := hL a haV
    have : L a = L a0 + s * m j := by
      have e : a = a0 + s • (fun k => if j = k then (1:ℝ) else 0) := by
        ext k; simp [a]
      rw [e, map_add, map_smul, smul_eq_mul]
    rw [this, hs, div_mul_cancel₀ _ hj.ne'] at hLa
    linarith
  set S : ℝ := ∑ i, -m i with hS
  have hSpos : 0 < S := by
    rcases (Finset.sum_nonneg (fun i _ => neg_nonneg.2 (hmle i)) : 0 ≤ S).eq_or_lt with h0 | h0
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => neg_nonneg.2 (hmle i))).1 h0.symm
      have hm0 : ∀ i, m i = 0 := fun i => by have := hz i (Finset.mem_univ i); linarith
      have := hL a0 ha0V
      rw [hLsum, hLsum] at this
      simp [hm0] at this
    · exact h0
  set ν : ι → ℝ := fun i => -m i / S with hν
  have hν0 : ∀ i, 0 ≤ ν i := fun i => div_nonneg (neg_nonneg.2 (hmle i)) hSpos.le
  have hν1 : ∑ i, ν i = 1 := by
    simp only [ν]; rw [← Finset.sum_div]; exact div_self hSpos.ne'
  have hm : ∀ i, m i = -S * ν i := by
    intro i; simp only [ν]; field_simp
  obtain ⟨x, hx⟩ := h ν hν0 hν1
  set ε : ℝ := c - ∑ i, ν i * φ i x with hε
  have hεpos : 0 < ε := by simp only [ε]; linarith
  set a : ι → ℝ := fun i => φ i x + ε / 2 with ha
  have haV : a ∈ V := ⟨x, fun i => by simp only [a]; linarith⟩
  have hLa := hL a haV
  rw [hLsum, hLsum] at hLa
  have e1 : ∑ i, a i * m i = -S * (∑ i, ν i * φ i x) + (-S * (ε / 2)) * ∑ i, ν i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm i]; simp only [a]; ring
  have e2 : ∑ i, (fun _ => c) i * m i = (-S * c) * ∑ i, ν i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm i]; ring
  rw [e1, e2, hν1] at hLa
  have : ∑ i, ν i * φ i x = c - ε := by simp only [ε]; ring
  rw [this] at hLa
  nlinarith [mul_pos hSpos hεpos]
