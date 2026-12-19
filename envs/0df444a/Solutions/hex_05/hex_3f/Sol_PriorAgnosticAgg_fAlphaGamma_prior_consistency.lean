-- Prove2me | solution 1 for PriorAgnosticAgg.fAlphaGamma_prior_consistency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:43:26.615541+00:00
-- url     : https://prove2.me/submissions/9fa7f6cc-51ad-489d-b917-748d690257b0

import Mathlib
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg

lemma fAlphaGamma_at_prior (α γ μ : ℝ) (h0 : 0 < μ) (h1 : μ < 1) :
    fAlphaGamma α γ μ μ μ = 1 / (1 + ((1 - μ) / μ) ^ (2 * α - γ)) := by
  have ht : 0 < (1 - μ) / μ := div_pos (by linarith) h0
  have hs : μ / (1 - μ) = ((1 - μ) / μ)⁻¹ := by rw [inv_div]
  unfold fAlphaGamma
  rw [if_neg (by linarith), if_neg (by linarith),
    if_neg (by push_neg; constructor <;> intro <;> linarith),
    if_neg (by push_neg; exact ⟨h0, h0⟩), if_neg (by push_neg; exact ⟨h1, h1⟩)]
  congr 2
  rw [hs, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, mul_assoc, ← Real.rpow_add ht,
    ← Real.rpow_add ht]
  ring_nf

lemma below_iff (μ e : ℝ) (h0 : 1 / 2 < μ) (h1 : μ < 1) :
    1 / (1 + ((1 - μ) / μ) ^ e) < μ ↔ e < 1 := by
  have hμ : 0 < μ := by linarith
  set t := (1 - μ) / μ with ht
  have tpos : 0 < t := div_pos (by linarith) hμ
  have tlt : t < 1 := by rw [ht, div_lt_one hμ]; linarith
  have hx : μ = 1 / (1 + t) := by rw [ht]; field_simp; ring
  have hp : 0 < t ^ e := Real.rpow_pos_of_pos tpos _
  have key : 1 / (1 + t ^ e) < μ ↔ t ^ (1:ℝ) < t ^ e := by
    rw [Real.rpow_one]
    conv_lhs => rw [hx]
    rw [one_div_lt_one_div (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith
  rw [key, Real.rpow_lt_rpow_left_iff_of_base_lt_one tpos tlt]

theorem fAlphaGamma_prior_consistency (α γ : ℝ) :
    ((∀ μ ∈ Set.Ioo (0:ℝ) 1, fAlphaGamma α γ μ μ μ = μ) ↔ 2 * α - γ = 1) ∧
      (∀ μ : ℝ, 1 / 2 < μ → μ < 1 → (fAlphaGamma α γ μ μ μ < μ ↔ 2 * α - γ < 1)) := by
  refine ⟨⟨fun h => ?_, fun h μ hμ => ?_⟩, fun μ h0 h1 => ?_⟩
  · have e := h (1/4) ⟨by norm_num, by norm_num⟩
    rw [fAlphaGamma_at_prior α γ (1/4) (by norm_num) (by norm_num)] at e
    have e3 : ((1 - 1/4) / (1/4) : ℝ) = 3 := by norm_num
    rw [e3] at e
    have hpos : 0 < (3:ℝ) ^ (2 * α - γ) := Real.rpow_pos_of_pos (by norm_num) _
    have e' : (3:ℝ) ^ (2 * α - γ) = (3:ℝ) ^ (1:ℝ) := by
      rw [Real.rpow_one]; field_simp at e; linarith
    exact le_antisymm ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 3)).1 e'.le)
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 3)).1 e'.ge)
  · rw [fAlphaGamma_at_prior α γ μ hμ.1 hμ.2, h, Real.rpow_one]
    have := hμ.1
    field_simp
    ring
  · rw [fAlphaGamma_at_prior α γ μ (by linarith) h1]
    exact below_iff μ _ h0 h1

theorem fAlphaGamma_prop53_shrinks_prior (μ : ℝ) (h0 : 1 / 2 < μ) (h1 : μ < 1) :
    fAlphaGamma 0.656089 0.498268 μ μ μ < μ :=
  ((fAlphaGamma_prior_consistency 0.656089 0.498268).2 μ h0 h1).2 (by norm_num)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α γ : ℝ) :
    ((∀ μ ∈ Set.Ioo (0:ℝ) 1, fAlphaGamma α γ μ μ μ = μ) ↔ 2 * α - γ = 1) ∧
      (∀ μ : ℝ, 1 / 2 < μ → μ < 1 → (fAlphaGamma α γ μ μ μ < μ ↔ 2 * α - γ < 1))  :=
  PriorAgnosticAgg.fAlphaGamma_prior_consistency α γ
