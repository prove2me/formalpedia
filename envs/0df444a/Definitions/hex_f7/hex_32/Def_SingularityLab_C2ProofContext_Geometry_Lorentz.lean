-- Prove2me | Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
-- name    : SingularityLab_C2ProofContext_Geometry_Lorentz
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:18:05.444982+00:00
-- url     : https://prove2.me/theorems/f732b9bb-3d22-5eac-8311-524c9ce2d190
-- title:
--   Singularity Theorems II: Lorentz construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.Lorentz`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.IsLorentzian.eq_smul_of_perp_null`, `SingularityLab.Geometry.IsLorentzian.pos_of_perp_timelike`, `SingularityLab.Geometry.exists_comb_perp`, `SingularityLab.Geometry.symm_form_comb`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/Lorentz.lean, retained whole commands within lines 37–182. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/Lorentz.lean#L37-L182. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz




namespace SingularityLab.Geometry

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





/-- Expansion of `b (a x + c y) (a x + c y)` for a symmetric form. -/
theorem symm_form_comb {b : E →L[ℝ] E →L[ℝ] ℝ} (hs : IsSymmForm b) (a c : ℝ) (x y : E) :
    b (a • x + c • y) (a • x + c • y) = a ^ 2 * b x x + 2 * a * c * b x y + c ^ 2 * b y y := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hs y x]
  ring

/-- For any `e, x, y` there is a nontrivial combination `a x + c y` orthogonal to `e`. -/
theorem exists_comb_perp (b : E →L[ℝ] E →L[ℝ] ℝ) (e x y : E) :
    ∃ a c : ℝ, (a ≠ 0 ∨ c ≠ 0) ∧ b e (a • x + c • y) = 0 := by
  by_cases h : b e y = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h]⟩
  · refine ⟨b e y, -b e x, Or.inl h, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    ring

namespace IsLorentzian

variable {b : E →L[ℝ] E →L[ℝ] ℝ}















/-- **`T⊥` is positive definite** for every timelike `T`. -/
theorem pos_of_perp_timelike (hb : IsLorentzian b) {T w : E} (hT : b T T < 0) (hw : b T w = 0)
    (hw0 : w ≠ 0) : 0 < b w w := by
  by_contra hle
  push Not at hle
  obtain ⟨e₀, -, hpos⟩ := hb.2
  obtain ⟨a, c, hac, hperp⟩ := exists_comb_perp b e₀ T w
  have hq := symm_form_comb hb.1 a c T w
  rw [hw] at hq
  by_cases hz : a • T + c • w = 0
  · have h1 : b T (a • T + c • w) = 0 := by rw [hz, map_zero]
    simp only [map_add, map_smul, smul_eq_mul, hw, mul_zero, add_zero] at h1
    have ha : a = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hT.ne
    rw [ha, zero_smul, zero_add] at hz
    have hc : c = 0 := by
      rcases smul_eq_zero.1 hz with h | h
      · exact h
      · exact absurd h hw0
    rcases hac with h | h <;> contradiction
  · have := hpos _ hperp hz
    rw [hq] at this
    nlinarith [sq_nonneg a, sq_nonneg c]



/-- For null `k ≠ 0`, the radical of `b` on `k⊥` is exactly `span k`: the screen quotient
`k⊥ / span k` carries a positive definite induced form. -/
theorem eq_smul_of_perp_null (hb : IsLorentzian b) {k w : E} (hk : b k k = 0) (hk0 : k ≠ 0)
    (hw : b k w = 0) (hww : b w w = 0) : ∃ c : ℝ, w = c • k := by
  obtain ⟨e₀, -, hpos⟩ := hb.2
  obtain ⟨a, c, hac, hperp⟩ := exists_comb_perp b e₀ k w
  have hq := symm_form_comb hb.1 a c k w
  rw [hk, hw, hww] at hq
  by_cases hz : a • k + c • w = 0
  · by_cases hc : c = 0
    · rw [hc, zero_smul, add_zero] at hz
      rcases hac with ha | ha
      · rcases smul_eq_zero.1 hz with h | h
        · exact absurd h ha
        · exact absurd h hk0
      · exact absurd hc ha
    · refine ⟨-a / c, ?_⟩
      have : c • w = -(a • k) := eq_neg_of_add_eq_zero_right hz
      calc w = c⁻¹ • (c • w) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = (-a / c) • k := by rw [this, smul_neg, smul_smul, neg_div, neg_smul, div_eq_inv_mul]
  · have := hpos _ hperp hz
    rw [hq] at this
    norm_num at this





end IsLorentzian

end SingularityLab.Geometry


