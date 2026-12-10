-- Prove2me | solution 1 for Mata2024.Bridges.discountedGeometricEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:33:59.670793+00:00
-- url     : https://prove2.me/submissions/ffd6aaa4-93d5-4578-81c2-9f78a98779a6

import Mathlib
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (w B : ℕ → Ω → ℝ≥0∞) (ρ C : ℝ≥0∞) (hρ : ρ < 1) (hC : C < ⊤)
    (hmw : ∀ n, Measurable (w n)) (hmB : ∀ n, Measurable (B n))
    (hw : ∀ n, (∫⁻ ω, w n ω ∂P) ≤ ρ^n)
    (hB : ∀ n, (∫⁻ ω, w n ω * B n ω ∂P) ≤ C*(∫⁻ ω,w n ω ∂P)) :
    (∫⁻ ω, ∑' n, w n ω*B n ω ∂P) < ⊤ := by
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => w n ω * B n ω) P :=
    fun n => ((hmw n).mul (hmB n)).aemeasurable
  rw [lintegral_tsum hm]
  calc
    _ ≤ ∑' n : ℕ, C*ρ^n := ENNReal.tsum_le_tsum (fun n => (hB n).trans
      (mul_le_mul' le_rfl (hw n)))
    _ = C*(1-ρ)⁻¹ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.mul_lt_top hC (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hρ))
