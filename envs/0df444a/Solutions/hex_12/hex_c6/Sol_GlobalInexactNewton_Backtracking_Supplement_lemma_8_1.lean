-- Prove2me | solution 1 for GlobalInexactNewton.Backtracking.Supplement.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:39.890181+00:00
-- url     : https://prove2.me/submissions/2a84b20a-fc29-4268-bcb5-ea6685dd347f

import Mathlib
import Definitions.hex_26.hex_f1.Def_GlobalInexactNewton_Backtracking_Method
import Definitions.hex_f6.hex_4d.Def_GlobalInexactNewton_Backtracking_Supplement_ResidualMinimizer

open GlobalInexactNewton
open GlobalInexactNewton.Backtracking
open GlobalInexactNewton.Backtracking.Supplement

open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution (A : E →L[ℝ] E) (b u₀ zi zj : E)
    (Ki Kj : Submodule ℝ E) (hsub : Ki ≤ Kj)
    (hi : IsResidualMinimizer A b u₀ Ki zi) (hj : IsResidualMinimizer A b u₀ Kj zj)
    (hρ : ‖b - A (u₀ + zj)‖ < ‖b - A (u₀ + zi)‖) :
    ∀ ρ ∈ Set.Icc ‖b - A (u₀ + zj)‖ ‖b - A (u₀ + zi)‖,
      ‖b - A (u₀ + residualSegment A b u₀ zi zj ρ)‖ = ρ := by
        intro ρ hρmem
        obtain ⟨hzi, -⟩ := hi
        obtain ⟨hzj, hmin⟩ := hj
        set rj := b - A (u₀ + zj) with hrj
        set ri := b - A (u₀ + zi) with hri
        -- orthogonality
        have horth : ∀ w ∈ Kj, inner ℝ rj (A w) = 0 := by
          intro w hw
          set c := inner ℝ rj (A w)
          set a := ‖A w‖ ^ 2
          have key : ∀ t : ℝ, ‖rj‖ ^ 2 ≤ ‖rj‖ ^ 2 - 2 * t * c + t ^ 2 * a := by
            intro t
            have h1 := hmin (zj + t • w) (Kj.add_mem hzj (Kj.smul_mem t hw))
            have h2 : b - A (u₀ + (zj + t • w)) = rj - t • A w := by
              simp only [hrj, map_add, map_smul]; abel
            rw [h2] at h1
            have h3 : ‖rj - t • A w‖ ^ 2 = ‖rj‖ ^ 2 - 2 * t * c + t ^ 2 * a := by
              rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
              ring
            rw [← h3]
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          have ha : 0 ≤ a := by positivity
          have := key (c / (a + 1))
          have hpos : 0 < a + 1 := by linarith
          have h4 : c ^ 2 * (a + 2) ≤ 0 := by
            have e : - 2 * (c / (a + 1)) * c + (c / (a + 1)) ^ 2 * a = - (c^2 * (a+2)) / (a+1)^2 := by
              field_simp; ring
            have : 0 ≤ - 2 * (c / (a + 1)) * c + (c / (a + 1)) ^ 2 * a := by linarith
            rw [e] at this
            have h5 : 0 ≤ -(c ^ 2 * (a + 2)) := by
              have := mul_nonneg this (le_of_lt (pow_pos hpos 2))
              rwa [div_mul_cancel₀ _ (ne_of_gt (pow_pos hpos 2))] at this
            linarith
          nlinarith [sq_nonneg c]
        set d := ri - rj with hd
        have hdA : d = - A (zi - zj) := by
          simp only [hd, hri, hrj, map_add, map_sub]; abel
        have hod : inner ℝ rj d = 0 := by
          rw [hdA, inner_neg_right, horth _ (Kj.sub_mem (hsub hzi) hzj), neg_zero]
        have hnorm : ∀ τ : ℝ, ‖rj + τ • d‖ ^ 2 = ‖rj‖ ^ 2 + τ ^ 2 * ‖d‖ ^ 2 := by
          intro τ
          rw [@norm_add_sq_real, real_inner_smul_right, hod, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          ring
        have hdi : ‖ri‖ ^ 2 = ‖rj‖ ^ 2 + ‖d‖ ^ 2 := by
          have := hnorm 1
          rw [one_smul, hd, add_sub_cancel] at this
          simpa using this
        have hseg : ∀ τ : ℝ, b - A (u₀ + (τ • zi + (1 - τ) • zj)) = rj + τ • d := by
          intro τ
          simp only [hd, hri, hrj, map_add, map_sub, map_smul, sub_smul, one_smul, smul_sub, smul_add]
          abel
        unfold residualSegment
        simp only
        rw [hseg]
        obtain ⟨hlo, hhi⟩ := hρmem
        have hrj0 : 0 ≤ ‖rj‖ := norm_nonneg _
        have hρ0 : 0 ≤ ρ := le_trans hrj0 hlo
        have hden : 0 < ‖ri‖ ^ 2 - ‖rj‖ ^ 2 := by nlinarith
        have hnum : 0 ≤ ρ ^ 2 - ‖rj‖ ^ 2 := by nlinarith
        have hq : 0 ≤ (ρ ^ 2 - ‖rj‖ ^ 2) / (‖ri‖ ^ 2 - ‖rj‖ ^ 2) := div_nonneg hnum hden.le
        rw [← sq_eq_sq₀ (norm_nonneg _) hρ0, hnorm, Real.sq_sqrt hq]
        have : ‖d‖ ^ 2 = ‖ri‖ ^ 2 - ‖rj‖ ^ 2 := by linarith
        rw [this, div_mul_cancel₀ _ (ne_of_gt hden)]
        ring
