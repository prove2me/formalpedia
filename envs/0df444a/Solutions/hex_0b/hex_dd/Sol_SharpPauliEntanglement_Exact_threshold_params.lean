-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.threshold_params
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:24.492129+00:00
-- url     : https://prove2.me/submissions/5fae8242-449b-4c9b-8e66-044b7b4c0ba2

import Definitions.hex_06.hex_04.Def_SharpPauliEntanglement_Exact_GraphWeights

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators

open SharpPauliEntanglement.Exact

theorem solution (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    0 < criticalX Δ ∧ criticalX Δ ≤ Real.sqrt 2 - 1 ∧
    2 * ((Δ - 1 : ℕ) : ℝ) * criticalX Δ = 1 - criticalX Δ ^ 2 ∧
    0 < criticalT Δ ∧ criticalT Δ ≤ criticalX Δ / (2 + criticalX Δ) ∧
    0 < criticalZ Δ ∧ criticalZ Δ < criticalX Δ / 2 ∧
    Real.tanh (criticalZ Δ) = criticalT Δ := by
  set b : ℝ := ((Δ - 1 : ℕ) : ℝ) with hbdef
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hbdef]; exact_mod_cast (by omega : 1 ≤ Δ - 1)
  set x := criticalX Δ with hxdef
  have hxeq : x = Real.sqrt (b ^ 2 + 1) - b := by simp [hxdef, criticalX, hbdef]
  have hsq : Real.sqrt (b ^ 2 + 1) ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsgt : b < Real.sqrt (b ^ 2 + 1) := by
    rw [Real.lt_sqrt (by linarith)]; linarith
  have hx0 : 0 < x := by rw [hxeq]; linarith
  have hid : 2 * b * x = 1 - x ^ 2 := by rw [hxeq]; nlinarith [hsq]
  have hx1 : x ≤ Real.sqrt 2 - 1 := by
    have h2 : (x + 1) ^ 2 ≤ 2 := by nlinarith
    have : x + 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le h2
    linarith
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hxh : x < 1 / 2 := by linarith
  -- t
  set r : ℝ := (1 - x) / (1 + x) with hr
  have hr0 : 0 < r := by rw [hr]; apply div_pos <;> linarith
  have hrinv : 1 + 2 * x / (1 - x) = r⁻¹ := by
    have hne : (1 - x) ≠ 0 := by linarith
    rw [hr, inv_div, eq_div_iff hne]; field_simp; ring
  have hbern : 2 + x ≤ r⁻¹ ^ (Δ - 1) := by
    have h := one_add_mul_le_pow (a := 2 * x / (1 - x))
      (by have : 0 ≤ 2 * x / (1 - x) := by apply div_nonneg <;> linarith
          linarith) (Δ - 1)
    rw [hrinv] at h
    have heq : 1 + ((Δ - 1 : ℕ) : ℝ) * (2 * x / (1 - x)) = 2 + x := by
      rw [← hbdef]
      have hne : (1 - x) ≠ 0 := by linarith
      field_simp
      nlinarith [hid]
    linarith
  have ht : criticalT Δ = x * r ^ (Δ - 1) := by simp [criticalT, hxdef, hr]
  have hrpow : r ^ (Δ - 1) ≤ 1 / (2 + x) := by
    rw [inv_pow] at hbern
    have hp : 0 < r ^ (Δ - 1) := pow_pos hr0 _
    rw [le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hbern hp.le
    rw [mul_inv_cancel₀ hp.ne'] at this
    linarith
  have ht0 : 0 < criticalT Δ := by rw [ht]; exact mul_pos hx0 (pow_pos hr0 _)
  have htle : criticalT Δ ≤ x / (2 + x) := by
    rw [ht]
    have := mul_le_mul_of_nonneg_left hrpow hx0.le
    calc x * r ^ (Δ - 1) ≤ x * (1 / (2 + x)) := this
      _ = x / (2 + x) := by ring
  have ht1 : criticalT Δ < 1 := by
    have : x / (2 + x) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  set t := criticalT Δ with htdef
  have htmem : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
  have hz : criticalZ Δ = Real.artanh t := by simp [criticalZ, htdef]
  refine ⟨hx0, hx1, hid, ht0, htle, ?_, ?_, ?_⟩
  · rw [hz]; exact Real.artanh_pos ⟨ht0, ht1⟩
  · rw [hz, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self htmem)]
    have hq : (1 + t) / (1 - t) ≤ 1 + x := by
      rw [div_le_iff₀ (by linarith)]
      have : t * (2 + x) ≤ x := by
        have := htle; rw [le_div_iff₀ (by linarith)] at this; linarith
      nlinarith
    have hl : Real.log ((1 + t) / (1 - t)) ≤ Real.log (1 + x) :=
      Real.log_le_log (div_pos (by linarith) (by linarith)) hq
    have hl2 : Real.log (1 + x) < 1 + x - 1 :=
      Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
    linarith
  · rw [hz]; exact Real.tanh_artanh htmem
