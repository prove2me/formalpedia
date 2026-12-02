-- Prove2me | solution 1 for RobustQueueRatio.SPStability.theorem_5_ii
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:02:27.493698+00:00
-- url     : https://prove2.me/submissions/3d86e45e-5788-478a-a34d-c856ec662911
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_43.hex_f7.Def_RobustQueueRatio_SPStability_Network
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
import Definitions.hex_03.hex_95.Def_RobustQueueRatio_SPStability_RatioMatrix
import Theorems.hex_a4.hex_8b.Thm_RobustQueueRatio_SPStability_theorem_6
import Theorems.hex_a6.hex_e0.Thm_RobustQueueRatio_SPStability_lemma_4
import Theorems.hex_01.hex_da.Thm_RobustQueueRatio_SPStability_lemma_3
import Theorems.hex_83.hex_99.Thm_RobustQueueRatio_SPStability_theorem_5_i
import Theorems.hex_6d.hex_97.Thm_RobustQueueRatio_SPStability_chenS_column_segment

open Matrix RobustQueueRatio.SPStability

lemma cs_diag_pos' {J : ℕ} (R : Matrix (Fin J) (Fin J) ℝ) (h : IsCompletelyS R) (k : Fin J) :
    0 < R k k := by
  obtain ⟨u, hu, hRu⟩ := h {k} (Finset.singleton_nonempty k)
  have h1 := hRu ⟨k, Finset.mem_singleton_self k⟩
  have h2 := hu ⟨k, Finset.mem_singleton_self k⟩
  have e : ((R.submatrix (Subtype.val : ({k} : Finset (Fin J)) → Fin J) Subtype.val) *ᵥ u)
      ⟨k, Finset.mem_singleton_self k⟩ = R k k * u ⟨k, Finset.mem_singleton_self k⟩ := by
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [Fintype.sum_eq_single ⟨k, Finset.mem_singleton_self k⟩]
    intro x hx
    exfalso; apply hx
    exact Subtype.ext (Finset.mem_singleton.mp x.2)
  rw [e] at h1
  exact pos_of_mul_pos_left h1 h2.le

theorem solution {J K : ℕ} (N : Network J K) (Δ₁ Δ₂ : Matrix (Fin K) (Fin J) ℝ) (lam : ℝ)
    (hΔ₁ : IsRatioMatrix N Δ₁) (hΔ₂ : IsRatioMatrix N Δ₂) (hnb : AreNeighbors ![Δ₁, Δ₂])
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (h₁ : IsUnit (reflInv N Δ₁).det) (h₂ : IsUnit (reflInv N Δ₂).det)
    (h₃ : IsUnit (reflInv N (lam • Δ₁ + (1 - lam) • Δ₂)).det) :
    AreNeighbors ![Δ₁, Δ₂, lam • Δ₁ + (1 - lam) • Δ₂] ∧
      (IsChenS (refl N Δ₁) (theta N Δ₁) → IsChenS (refl N Δ₂) (theta N Δ₂) →
        IsChenS (refl N (lam • Δ₁ + (1 - lam) • Δ₂)) (theta N (lam • Δ₁ + (1 - lam) • Δ₂))) := by
  have h6 := theorem_6 N Δ₁ Δ₂ lam hΔ₁ hΔ₂ hnb hlam₀ hlam₁ h₁ h₂ h₃
  dsimp only at h6
  refine ⟨h6.1, fun hc1 hc2 => ?_⟩
  by_cases hex : ∃ j, ∃ i, Δ₁ i j ≠ Δ₂ i j
  swap
  · push Not at hex
    have hΔ : Δ₁ = Δ₂ := by ext i j; exact hex j i
    have : lam • Δ₁ + (1 - lam) • Δ₂ = Δ₁ := by
      rw [← hΔ, ← add_smul]; simp
    rw [this]; exact hc1
  obtain ⟨k, i₀, hk₀⟩ := hex
  have hk : ∀ i j, j ≠ k → Δ₁ i j = Δ₂ i j := by
    intro i j hj
    by_contra hne
    apply hj
    apply hnb
    · exact ⟨0, 1, i, by simpa using hne⟩
    · exact ⟨0, 1, i₀, by simpa using hk₀⟩
  set B₁ := reflInv N Δ₁ with hB₁
  set B₂ := reflInv N Δ₂ with hB₂
  have hlin : ∀ t : ℝ, reflInv N (t • Δ₁ + (1 - t) • Δ₂) = t • B₁ + (1 - t) • B₂ := by
    intro t; simp [hB₁, hB₂, reflInv, Matrix.mul_add, Matrix.mul_smul]
  have hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j := by
    intro i j hj
    simp only [hB₁, hB₂, reflInv, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [hk l j hj]
  -- same sign of determinants
  have h4 := lemma_4 N Δ₁ Δ₂ k lam hΔ₁ hΔ₂ hk hlam₀ hlam₁ h₁ h₂ h₃
  dsimp only at h4
  have hrow := congrFun h4.2.1 k
  simp only [Pi.smul_apply, smul_eq_mul] at hrow
  have hd1 := cs_diag_pos' _ hc1.1 k
  have hd2 := cs_diag_pos' _ hc2.1 k
  have hdet1 : (reflInv N Δ₁).det ≠ 0 := h₁.ne_zero
  have hratio : 0 < (reflInv N Δ₂).det / (reflInv N Δ₁).det := by
    rw [hrow] at hd1
    exact pos_of_mul_pos_left hd1 hd2.le
  have hsignB : 0 < (reflInv N Δ₁).det * (reflInv N Δ₂).det := by
    have : (reflInv N Δ₁).det * (reflInv N Δ₂).det =
        (reflInv N Δ₂).det / (reflInv N Δ₁).det * ((reflInv N Δ₁).det * (reflInv N Δ₁).det) := by
      field_simp
    rw [this]; exact mul_pos hratio (mul_self_pos.mpr hdet1)
  have hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (t • B₁ + (1 - t) • B₂).det ∧ IsCompletelyS (t • B₁ + (1 - t) • B₂)⁻¹ := by
    intro t ht0 ht1
    rcases ht0.lt_or_eq with ht0' | ht0'
    · rcases ht1.lt_or_eq with ht1' | ht1'
      · rw [← hlin t]
        have hu := (lemma_3 N Δ₁ Δ₂ t hΔ₁ hΔ₂ hnb ht0' ht1' h₁ h₂ hsignB).2
        exact ⟨hu, (theorem_5_i N Δ₁ Δ₂ t hΔ₁ hΔ₂ hnb ht0' ht1' h₁ h₂ hu).2 hc1.1 hc2.1⟩
      · rw [ht1', one_smul, sub_self, zero_smul, add_zero]; exact ⟨h₁, hc1.1⟩
    · rw [← ht0', zero_smul, zero_add, sub_zero, one_smul]; exact ⟨h₂, hc2.1⟩
  have := chenS_column_segment B₁ B₂ k hcol (N.ρ - fun _ => (1 : ℝ)) hB hc1 hc2 lam hlam₀.le hlam₁.le
  rw [← hlin lam] at this
  exact this
