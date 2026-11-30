-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_inverse_square_penalty_realizable_consistency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:50:39.044177+00:00
-- url     : https://prove2.me/submissions/54d062bd-d1e5-4750-837d-a7d8a60a7c1f

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_41.hex_f6.Thm_FoundationsML_ModelSelection_srm_inverse_square_penalty_expected_fast_rate

open MeasureTheory Filter Topology

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ k, MeasurableSet {x | h k x ≠ c x})
    (sel : (m : ℕ) → (Fin m → X) → ℕ) (hsel_meas : ∀ m, Measurable (sel m))
    (hsel1 : ∀ m S, 1 ≤ sel m S)
    (hopt : ∀ m (S : Fin m → X) k, 1 ≤ k →
      EmpiricalError S c (h (sel m S)) + Real.log (Real.pi ^ 2 * (sel m S : ℝ) ^ 2 / 6) / m ≤
        EmpiricalError S c (h k) + Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / m)
    (k0 : ℕ) (hk0 : 1 ≤ k0) (hzero : GeneralizationError D c (h k0) = 0) :
    Tendsto (fun m : ℕ => ∫ S, GeneralizationError D c (h (sel m S))
      ∂(Measure.pi (fun _ : Fin m => D))) atTop (𝓝 0) := by
  set L : ℝ := 2 * Real.log (Real.pi ^ 2 * (k0 : ℝ) ^ 2 / 6) with hL
  have hup : ∀ m : ℕ, 1 ≤ m → ∫ S, GeneralizationError D c (h (sel m S))
      ∂(Measure.pi (fun _ : Fin m => D)) ≤ L / m := by
    intro m hm
    have := srm_inverse_square_penalty_expected_fast_rate D c h hA m hm (sel m) (hsel_meas m)
      (hsel1 m) (hopt m) k0 hk0
    rw [hzero, mul_zero, zero_add] at this
    simpa [hL] using this
  have hlow : ∀ m : ℕ, 0 ≤ ∫ S, GeneralizationError D c (h (sel m S))
      ∂(Measure.pi (fun _ : Fin m => D)) :=
    fun m => integral_nonneg (fun S => ENNReal.toReal_nonneg)
  have hlim : Tendsto (fun m : ℕ => L / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall hlow) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact hup m hm
