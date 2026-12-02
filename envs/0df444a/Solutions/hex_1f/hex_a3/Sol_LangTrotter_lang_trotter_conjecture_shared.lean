-- Prove2me | solution 1 for LangTrotter.lang_trotter_conjecture_shared
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-01T21:16:12.543376+00:00
-- url     : https://prove2.me/submissions/f652c014-d552-4f49-aba0-586373dde3df
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d7.hex_cf.Def_LangTrotter
import Theorems.hex_18.hex_a2.Thm_LangTrotter_constant_nonneg
import Theorems.hex_83.hex_4c.Thm_LangTrotter_asymptotic_of_pos_constant
import Theorems.hex_6e.hex_a9.Thm_LangTrotter_finite_of_zero_constant

open LangTrotter Filter

namespace LangTrotter

/-- A bounded count forces the normalized count to tend to zero. This is the
elementary analytic step in the zero-constant case: if `count ≤ K`, then
`count * log N / sqrt N` is squeezed between `0` and `K * log N / sqrt N`,
and the latter tends to zero. -/
lemma normalizedCount_tendsto_zero_of_bounded (A B a : ℤ) {K : ℕ}
    (hK : ∀ N : ℕ, count A B a N ≤ K) :
    Tendsto (normalizedCount A B a) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.sqrt (N : ℝ))
      atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
      |>.tendsto_div_nhds_zero
    have hnat := h.comp tendsto_natCast_atTop_atTop
    simpa [Real.sqrt_eq_rpow, Function.comp_def] using hnat
  have hbound : ∀ N : ℕ,
      ‖normalizedCount A B a N‖ ≤
        (K : ℝ) * (|Real.log (N : ℝ)| / Real.sqrt (N : ℝ)) := by
    intro N
    have hc0 : (0 : ℝ) ≤ (count A B a N : ℝ) := Nat.cast_nonneg _
    have hcK : (count A B a N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK N
    have hs : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have hl : (0 : ℝ) ≤ |Real.log (N : ℝ)| := abs_nonneg _
    unfold normalizedCount
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hs]
    calc
      (count A B a N : ℝ) * |Real.log (N : ℝ)| / Real.sqrt (N : ℝ)
          ≤ (K : ℝ) * |Real.log (N : ℝ)| / Real.sqrt (N : ℝ) := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcK hl) hs
      _ = (K : ℝ) * (|Real.log (N : ℝ)| / Real.sqrt (N : ℝ)) := by ring
  have hKlog : Tendsto
      (fun N : ℕ => (K : ℝ) * (|Real.log (N : ℝ)| / Real.sqrt (N : ℝ)))
      atTop (nhds 0) := by
    have h := hlog.abs.const_mul (K : ℝ)
    simpa [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc] using h
  exact squeeze_zero_norm hbound hKlog

end LangTrotter

theorem solution (A B a : ℤ)
    (hΔ : discriminant A B ≠ 0) (hNC : NonCM A B) :
    0 ≤ langTrotterConstant A B a ∧
    Filter.Tendsto (normalizedCount A B a) Filter.atTop
      (nhds (langTrotterConstant A B a)) ∧
    (langTrotterConstant A B a = 0 →
      ∃ K : ℕ, ∀ N : ℕ, count A B a N ≤ K) := by
  have hnonneg : 0 ≤ langTrotterConstant A B a :=
    constant_nonneg A B a hΔ hNC
  refine ⟨hnonneg, ?_, ?_⟩
  · rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact asymptotic_of_pos_constant A B a hΔ hNC hpos
    · have hbdd := finite_of_zero_constant A B a hΔ hNC hzero.symm
      obtain ⟨K, hK⟩ := hbdd
      have hz := normalizedCount_tendsto_zero_of_bounded A B a hK
      simpa [hzero] using hz
  · intro hC0
    exact finite_of_zero_constant A B a hΔ hNC hC0
