-- Prove2me | solution 1 for SeqExpDiffusion.proposition_5_constants
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:37.229742+00:00
-- url     : https://prove2.me/submissions/93d7a515-4e78-456c-939a-f22c9e93c703

import Definitions.hex_f1.hex_19.Def_SeqExpDiffusion_gammaOf
import Definitions.hex_52.hex_ba.Def_SeqExpDiffusion_contValue

open MeasureTheory ProbabilityTheory Set SeqExpDiffusion
open scoped NNReal ENNReal

private theorem term_deriv {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (p C : ℝ) :
    HasDerivAt (fun x : ℝ => C * (1 - x) ^ p * x ^ (1 - p))
      ((1 - p - d) * (C * (1 - d) ^ p * d ^ (1 - p)) / (d * (1 - d))) d := by
  have h₀ := hd.1.ne'
  have h₁ := (sub_pos.mpr hd.2).ne'
  have hf := ((hasDerivAt_id' d).const_sub 1).rpow_const (p := p) (Or.inl h₁)
  have hg := (hasDerivAt_id' d).rpow_const (p := 1 - p) (Or.inl h₀)
  convert! (hf.const_mul C).fun_mul hg using 1
  rw [Real.rpow_sub_one h₁ p, Real.rpow_sub_one h₀ (1 - p)]
  field_simp
  ring

private theorem slope_iff {f : ℝ → ℝ} {m d : ℝ} (h : HasDerivAt f m d) (b : ℝ) :
    HasDerivAt f b d ↔ m = b :=
  ⟨fun hb => h.unique hb, fun e => e ▸ h⟩

-- A and B are the two summands of the continuation value at d.
private theorem matching_system {g d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hg : 2 * g - 1 ≠ 0) (A B a b : ℝ) :
    (A + B = a + b * d ∧
        (1 - g - d) * A / (d * (1 - d)) + (g - d) * B / (d * (1 - d)) = b) ↔
      (A = ((g - 1) * d * b + (g - d) * a) / (2 * g - 1) ∧
       B = (g * d * b + (g - 1 + d) * a) / (2 * g - 1)) := by
  have hden := (mul_pos hd.1 (sub_pos.mpr hd.2)).ne'
  rw [← add_div, div_eq_iff hden, eq_div_iff hg, eq_div_iff hg]
  constructor
  · rintro ⟨hv, hs⟩
    constructor
    · linear_combination (g - d) * hv - hs
    · linear_combination hs - (1 - g - d) * hv
  · rintro ⟨hA, hB⟩
    constructor
    · apply mul_right_cancel₀ hg
      linear_combination hA + hB
    · apply mul_right_cancel₀ hg
      linear_combination (1 - g - d) * hA + (g - d) * hB

private theorem unscale_term {d k : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hk : k ≠ 0)
    (p C N : ℝ) :
    C * (1 - d) ^ p * d ^ (1 - p) = N / k ↔
      C = N / (k * d) * (d / (1 - d)) ^ p := by
  have h₀ := hd.1
  have h₁ := sub_pos.mpr hd.2
  have hpos := mul_pos (Real.rpow_pos_of_pos h₁ p) (Real.rpow_pos_of_pos h₀ (1 - p))
  rw [mul_assoc, ← eq_div_iff hpos.ne']
  rw [Real.rpow_sub h₀ 1 p, Real.rpow_one, Real.div_rpow h₀.le h₁.le]
  field_simp

theorem solution (r σ : ℝ) (hr : 0 < r) (hσ : 0 < σ) (αt βt d : ℝ)
    (hd : d ∈ Ioo (0 : ℝ) 1) (C₀ C₁ : ℝ) :
    (contValue (gammaOf r σ) C₀ C₁ d = αt + βt * d ∧
        HasDerivAt (contValue (gammaOf r σ) C₀ C₁) βt d) ↔
      (C₀ = ((gammaOf r σ - 1) * d * βt + (gammaOf r σ - d) * αt) /
            ((2 * gammaOf r σ - 1) * d) * (d / (1 - d)) ^ gammaOf r σ ∧
        C₁ = (gammaOf r σ * d * βt + (gammaOf r σ - 1 + d) * αt) /
            ((2 * gammaOf r σ - 1) * d) * ((1 - d) / d) ^ (gammaOf r σ - 1)) := by
  set g := gammaOf r σ
  have hg : 2 * g - 1 ≠ 0 := by
    rw [show 2 * g - 1 = Real.sqrt (1 + 8 * r / σ ^ 2) by unfold g gammaOf; ring]
    positivity
  have h₁ := term_deriv hd (1 - g) C₁
  rw [sub_sub_cancel] at h₁
  have h := (term_deriv hd g C₀).fun_add h₁
  unfold contValue
  rw [slope_iff h, matching_system hd hg, unscale_term hd hg g C₀]
  apply and_congr Iff.rfl
  have he := unscale_term hd hg (1 - g) C₁ (g * d * βt + (g - 1 + d) * αt)
  have hinv : (d / (1 - d)) ^ (1 - g) = ((1 - d) / d) ^ (g - 1) := by
    rw [← neg_sub g 1, Real.rpow_neg_eq_inv_rpow, inv_div]
  rwa [sub_sub_cancel, hinv] at he
