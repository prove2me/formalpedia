-- Prove2me | solution 1 for Gadjev2026Hardy.fStar_pos
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T20:30:57.588214+00:00
-- url     : https://prove2.me/submissions/f3ffb935-3bf4-4c77-a68e-00485f260ad3

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib
set_option autoImplicit false

namespace Gadjev2026Hardy
open Finset Real Filter

theorem fStar_pos_arch {p b α x : ℝ} (hp : 2 < p) (hb : 1 < b) (hα : IsAlphaRoot p b α)
    (hx1 : 1 ≤ x) (hxb : x < b) : 0 < fStar p α x := by
  obtain ⟨hlo, hhi, htan⟩ := hα
  have hL : 0 < Real.log b := Real.log_pos hb
  have hα0 : 0 < α := lt_trans (by positivity) hlo
  have hq : 0 < conjExp p := by unfold conjExp; exact div_pos (by linarith) (by linarith)
  have hx0 : 0 < x := by linarith
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlxb : Real.log x < Real.log b := Real.log_lt_log hx0 hxb
  set s := α * Real.log b with hs
  set t := α * Real.log x with ht
  have ht0 : 0 ≤ t := mul_nonneg hα0.le hlx0
  have hts : t < s := mul_lt_mul_of_pos_left hlxb hα0
  have hsπ : s < π := by
    have := (lt_div_iff₀ hL).1 hhi; linarith
  have hsπ2 : π / 2 < s := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log b)).1 hlo; nlinarith
  have hkey : 0 < α * conjExp p * Real.cos t + Real.sin t := by
    rcases lt_trichotomy t (π / 2) with h | h | h
    · have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
      have hsn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
      have := mul_pos (mul_pos hα0 hq) hc
      linarith
    · rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
    · have hcs : Real.cos s < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hsπ2 (by linarith)
      have hsin_s : Real.sin s = -(α * conjExp p) * Real.cos s := by
        rw [Real.tan_eq_sin_div_cos] at htan
        have e : Real.sin s / Real.cos s = -(α * conjExp p) := by linarith
        rwa [div_eq_iff hcs.ne] at e
      have hneg : Real.sin (t - s) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      rw [Real.sin_sub, hsin_s] at hneg
      have : Real.cos s * (α * conjExp p * Real.cos t + Real.sin t) < 0 := by linarith
      exact pos_of_mul_neg_right this hcs.le
  unfold fStar
  exact mul_pos (Real.rpow_pos_of_pos hx0 _) hkey

end Gadjev2026Hardy

open Finset Real Filter

open Gadjev2026Hardy in
theorem solution {p b α x : ℝ} (hp : 2 < p) (hb : 1 < b) (hα : IsAlphaRoot p b α)
    (hx1 : 1 ≤ x) (hxb : x < b) : 0 < fStar p α x :=
  Gadjev2026Hardy.fStar_pos_arch hp hb hα hx1 hxb
