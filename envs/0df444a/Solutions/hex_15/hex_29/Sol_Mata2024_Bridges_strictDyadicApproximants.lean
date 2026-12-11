-- Prove2me | solution 1 for Mata2024.Bridges.strictDyadicApproximants
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:45:41.338658+00:00
-- url     : https://prove2.me/submissions/819347e1-f59f-4588-8f6e-996c50d1eb8a

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    (∀ n, Measurable (C n)) ∧ ∀ t : ℝ≥0,
      (∀ n, t < d n (C n t)) ∧ Tendsto (fun n => d n (C n t)) atTop (𝓝 t) := by
  dsimp only
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  refine ⟨fun n => (Nat.measurable_ceil.comp (measurable_coe_nnreal_real.mul_const _)).add_const 1, fun t => ⟨?_,?_⟩⟩
  · intro n
    change t < ((Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1:ℕ):ℝ≥0)/(2:ℝ≥0)^n
    rw [lt_div_iff₀ (by positivity)]
    let N := Nat.ceil ((t:ℝ)*(2:ℝ)^n)
    have h₁ : (t:ℝ)*(2:ℝ)^n ≤ (N:ℝ) := Nat.le_ceil _
    have h₂ : (N:ℝ) < ((N+1:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self N
    change t*(2:ℝ≥0)^n < ((N+1:ℕ):ℝ≥0)
    exact_mod_cast h₁.trans_lt h₂
  · have H := AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t
    have Z : Tendsto (fun k : ℕ => (1:ℝ≥0)/(2:ℝ≥0)^k) atTop (𝓝 0) := by
      have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ≥0) ≤ (2:ℝ≥0)⁻¹ from bot_le) (by norm_num : (2:ℝ≥0)⁻¹ < 1)
      simpa only [one_div,inv_pow] using hz
    have hh := H.add Z
    simp only [add_zero] at hh
    convert hh using 1
    funext n
    simp [C,d,Nat.cast_succ,add_div]
