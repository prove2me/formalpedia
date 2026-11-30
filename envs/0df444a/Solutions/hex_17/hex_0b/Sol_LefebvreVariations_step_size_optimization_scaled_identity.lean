-- Prove2me | solution 1 for LefebvreVariations.step_size_optimization_scaled_identity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T00:28:01.539401+00:00
-- url     : https://prove2.me/submissions/1224f6af-f776-4061-aa93-becab0c262a4

import Mathlib


open Matrix

theorem solution {d : ℕ} (c σ l : ℝ) (hc : 0 < c) (hσ : 0 < σ) (hl : 0 < l)
    (b : Fin d → ℝ) (hb : b = fun _ => 1) (D : Matrix (Fin d) (Fin d) ℝ)
    (hD : D = (l ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    IsLeast {v : ℝ | ∃ z : Fin d → ℝ, (∀ i, 0 < z i) ∧
        v = (c + (2 * σ)⁻¹ * (z ⬝ᵥ (D *ᵥ z))) / (b ⬝ᵥ z)}
      (Real.sqrt (2 * c / (σ * (b ⬝ᵥ (D⁻¹ *ᵥ b))))) ∧
    (∀ i, 0 < (Real.sqrt (2 * c * σ / (b ⬝ᵥ (D⁻¹ *ᵥ b))) • (D⁻¹ *ᵥ b)) i) ∧
    (c + (2 * σ)⁻¹ * ((Real.sqrt (2 * c * σ / (b ⬝ᵥ (D⁻¹ *ᵥ b))) • (D⁻¹ *ᵥ b)) ⬝ᵥ
        (D *ᵥ (Real.sqrt (2 * c * σ / (b ⬝ᵥ (D⁻¹ *ᵥ b))) • (D⁻¹ *ᵥ b))))) /
        (b ⬝ᵥ (Real.sqrt (2 * c * σ / (b ⬝ᵥ (D⁻¹ *ᵥ b))) • (D⁻¹ *ᵥ b))) =
      Real.sqrt (2 * c / (σ * (b ⬝ᵥ (D⁻¹ *ᵥ b)))) := by
  set m : ℝ := l ^ 2 with hm
  have hm0 : 0 < m := by positivity
  have hDinv : D⁻¹ = m⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    subst hD
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hm0.ne', one_smul]
  have hv : D⁻¹ *ᵥ b = fun _ => m⁻¹ := by
    rw [hDinv, hb]; ext i; simp [Matrix.smul_mulVec]
  have hDz : ∀ z : Fin d → ℝ, z ⬝ᵥ (D *ᵥ z) = m * ∑ i, z i ^ 2 := by
    intro z; subst hD
    simp [Matrix.smul_mulVec, dotProduct, Finset.mul_sum, sq]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hbz : ∀ z : Fin d → ℝ, b ⬝ᵥ z = ∑ i, z i := by
    intro z; subst hb; simp [dotProduct]
  rw [hv]
  have hbv : b ⬝ᵥ (fun _ : Fin d => m⁻¹) = (d : ℝ) * m⁻¹ := by
    rw [hbz]; simp
  rw [hbv]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩, ?_⟩, fun i => Fin.elim0 i, ?_⟩
    · simp
    · rintro v ⟨z, -, rfl⟩; simp
    · simp
  set n : ℝ := (d : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hd
  set T := Real.sqrt (2 * c / (σ * (n * m⁻¹))) with hT
  set t := Real.sqrt (2 * c * σ / (n * m⁻¹)) with ht
  have hT0 : 0 < T := Real.sqrt_pos.2 (by positivity)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hT2 : T ^ 2 = 2 * c * m / (σ * n) := by
    rw [hT, Real.sq_sqrt (by positivity)]; field_simp
  have ht2 : t ^ 2 = 2 * c * σ * m / n := by
    rw [ht, Real.sq_sqrt (by positivity)]; field_simp
  have hval : (c + (2 * σ)⁻¹ * ((t • fun _ : Fin d => m⁻¹) ⬝ᵥ (D *ᵥ (t • fun _ : Fin d => m⁻¹)))) /
      (b ⬝ᵥ (t • fun _ : Fin d => m⁻¹)) = T := by
    rw [hDz, hbz]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hn]
    have hTt : T * t = 2 * c * m / n := by
      have h : (T * t) ^ 2 = (2 * c * m / n) ^ 2 := by
        rw [mul_pow, hT2, ht2]; field_simp
      exact (sq_eq_sq₀ (mul_pos hT0 ht0).le (div_pos (by nlinarith) hn0).le).1 h
    field_simp
    rw [ht2] at *
    field_simp at hTt ⊢
    nlinarith [hTt, ht2]
  refine ⟨⟨⟨_, fun _ => mul_pos ht0 (inv_pos.2 hm0), hval.symm⟩, ?_⟩,
    fun _ => mul_pos ht0 (inv_pos.2 hm0), hval⟩
  rintro v ⟨z, hz, rfl⟩
  rw [hDz, hbz]
  have hS : 0 < ∑ i, z i := Finset.sum_pos (fun i _ => hz i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hCS : (∑ i, z i) ^ 2 ≤ n * ∑ i, z i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := z)
    simpa [hn] using this
  rw [le_div_iff₀ hS]
  set S := ∑ i, z i
  set Q := ∑ i, z i ^ 2
  have hkey : T * S ≤ c + m * S ^ 2 / (2 * σ * n) := by
    have h1 : m * S ^ 2 / (2 * σ * n) = T ^ 2 * S ^ 2 / (4 * c) := by
      rw [hT2]; field_simp; ring
    rw [h1]
    rw [show c + T ^ 2 * S ^ 2 / (4 * c) = (4 * c ^ 2 + T ^ 2 * S ^ 2) / (4 * c) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * c - T * S)]
  have h2 : m * S ^ 2 / (2 * σ * n) ≤ (2 * σ)⁻¹ * (m * Q) := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 * σ)⁻¹ * (m * Q) * (2 * σ * n) = m * (n * Q) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hCS hm0.le
  linarith
