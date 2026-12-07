-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_cumulant_at_finite_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T12:55:09.622326+00:00
-- url     : https://prove2.me/submissions/91785654-6d85-4f87-919b-291a60f588ca

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_77.hex_5a.Thm_Kyprianou_Ch10_Grey_cumulant_exponential_squeeze
import Mathlib.Analysis.Convex.Slope

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (h0 : Mechanism.psi T 0 = 0)
    (hn : ∀ r : Time, 0 ≤ Mechanism.psi T r)
    (t : ℝ) (ht : 0 ≤ t) (θ : Time) (hθ : 0 < θ) :
    0 < u t θ := by
  have hθR : 0 < (θ : ℝ) := by exact_mod_cast hθ
  let b := Mechanism.psi T θ / (θ : ℝ)
  have hc := (branching_psi_continuous_convex T).2.2
  have hb (v : ℝ) (hv : 0 ≤ v) (hvθ : v ≤ (θ : ℝ)) :
      0 * v ≤ Mechanism.psi T v.toNNReal ∧ Mechanism.psi T v.toNNReal ≤ b*v := by
    refine ⟨by simpa using hn v.toNNReal,?_⟩
    rcases eq_or_lt_of_le hvθ with h | h
    · subst v
      rw [Real.toNNReal_coe]
      exact (div_mul_cancel₀ _ hθR.ne').symm.le
    rcases eq_or_lt_of_le hv with he | he
    · simp [← he,h0]
    have H := hc.secant_mono_aux1 (x := (0 : ℝ)) (y := v) (z := (θ : ℝ))
      (by simp) θ.coe_nonneg he h
    simp only [Real.toNNReal_zero,Real.toNNReal_coe,h0,sub_zero,mul_zero,zero_add] at H
    dsimp only [b]
    rw [mul_comm,← mul_div_assoc]
    exact (le_div_iff₀ hθR).mpr (by simpa [mul_comm] using H)
  exact (mul_pos hθR (Real.exp_pos _)).trans_le
    (cumulant_exponential_squeeze T u hu hn θ 0 b hb t ht).1
