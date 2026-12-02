-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.eq_C_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:10:38.37071+00:00
-- url     : https://prove2.me/submissions/3011c69d-37f9-412b-a597-a04ae3e25e27

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

open SmoothAmbEq.Gaussian

theorem solution (M : Model) {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (z β : ℝ) {t s : ℝ} (ht : 0 ≤ t)
    (hts : t ≤ s) (ω : Ω) :
    betaZ M W z t β s ω ^ 2 ≤ 3 * M.σ₀ ^ 4 * ((M.ζ t ^ 2)⁻¹ * β ^ 2 + z ^ 2 * (M.σ ^ 4)⁻¹ * (s - t) ^ 2
      + (M.σ ^ 2)⁻¹ * (W s.toNNReal ω - W t.toNNReal ω) ^ 2) := by
  have hσ := M.hσ; have hσ₀ := M.hσ₀
  have hs : 0 ≤ s := ht.trans hts
  have hζ0 : 0 ≤ M.ζ s := by unfold Model.ζ; positivity
  have hζle : M.ζ s ≤ M.σ₀ ^ 2 := by
    unfold Model.ζ
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs (pow_nonneg (sq_nonneg M.σ₀) 2), sq_nonneg M.σ₀]
  have hζ2 : M.ζ s ^ 2 ≤ M.σ₀ ^ 4 := by
    have := pow_le_pow_left₀ hζ0 hζle 2
    calc M.ζ s ^ 2 ≤ (M.σ₀ ^ 2) ^ 2 := this
      _ = M.σ₀ ^ 4 := by ring
  set a := β / M.ζ t
  set b := z * (s - t) / M.σ ^ 2
  set c := (W s.toNNReal ω - W t.toNNReal ω) / M.σ
  have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have hsum : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
  have e : a ^ 2 + b ^ 2 + c ^ 2 = (M.ζ t ^ 2)⁻¹ * β ^ 2 + z ^ 2 * (M.σ ^ 4)⁻¹ * (s - t) ^ 2
      + (M.σ ^ 2)⁻¹ * (W s.toNNReal ω - W t.toNNReal ω) ^ 2 := by
    simp only [a, b, c]; field_simp
  have hb : betaZ M W z t β s ω = M.ζ s * (a + b + c) := rfl
  rw [hb, mul_pow, ← e]
  calc M.ζ s ^ 2 * (a + b + c) ^ 2 ≤ M.σ₀ ^ 4 * (3 * (a ^ 2 + b ^ 2 + c ^ 2)) :=
        mul_le_mul hζ2 h3 (sq_nonneg _) (by positivity)
    _ = 3 * M.σ₀ ^ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring

