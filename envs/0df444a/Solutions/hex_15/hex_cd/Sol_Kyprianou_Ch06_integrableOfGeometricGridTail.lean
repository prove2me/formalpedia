-- Prove2me | solution 1 for Kyprianou.Ch06.integrableOfGeometricGridTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:31:12.369131+00:00
-- url     : https://prove2.me/submissions/cfa7afa9-92c4-4b24-ab5c-442353c543c5

import Theorems.hex_15.hex_83.Thm_Kyprianou_Ch06_continuousClockFiniteHorizonGeometricTail
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A finite geometric tail on a positive grid implies integrability. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : Omega → NNReal) (hY : Measurable Y)
    (a : NNReal) (ha : 0 < a) (rho : ENNReal) (hrho : rho < 1)
    (htail : ∀ n : ℕ, P {w | (n:NNReal)*a < Y w} ≤ rho^n) :
    Integrable (fun w => (Y w:ℝ)) P := by
  let E (n : ℕ) : Set Omega := {w | (n:NNReal)*a < Y w}
  let f (n : ℕ) : Omega → ENNReal := (E n).indicator (fun _ => (a:ENNReal))
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const hY
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hE n)
  have hpoint (w : Omega) : (Y w:ENNReal) ≤ ∑' n : ℕ, f n w := by
    let k := ⌈Y w/a⌉₊
    have hk : Y w ≤ (k:NNReal)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
    have hsum : (∑ n ∈ Finset.range k, f n w) = (k:ENNReal)*(a:ENNReal) := by
      calc
        _ = ∑ n ∈ Finset.range k, (a:ENNReal) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hn' : n < k := Finset.mem_range.mp hn
          have hx : (n:NNReal) < Y w/a := Nat.lt_ceil.mp hn'
          exact indicator_of_mem (show w ∈ E n from (lt_div_iff₀ ha).mp hx) (fun _ : Omega => (a:ENNReal))
        _ = _ := by simp
    calc
      (Y w:ENNReal) ≤ (k:ENNReal)*(a:ENNReal) := by exact_mod_cast hk
      _ = ∑ n ∈ Finset.range k, f n w := hsum.symm
      _ ≤ ∑' n : ℕ, f n w := ENNReal.sum_le_tsum _
  refine ⟨hY.coe_nnreal_real.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal]
  calc
    (∫⁻ w, (Y w:ENNReal) ∂P) ≤ ∫⁻ w, ∑' n, f n w ∂P :=
      lintegral_mono hpoint
    _ = ∑' n, ∫⁻ w, f n w ∂P := lintegral_tsum (fun n => (hf n).aemeasurable)
    _ ≤ ∑' n : ℕ, (a:ENNReal)*rho^n := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [show f n = (E n).indicator (fun _ => (a:ENNReal)) from rfl,
        lintegral_indicator (hE n),lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact mul_le_mul_right (htail n) _
    _ = (a:ENNReal)*(1-rho)⁻¹ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hrho))
