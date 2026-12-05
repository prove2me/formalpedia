-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.half_stable_source_package
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:13:56.154923+00:00
-- url     : https://prove2.me/submissions/4b007c8f-f344-4f39-8a0c-3a57323decb9

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_56.hex_58.Thm_Kyprianou_Ch08_StageB_real_subordinator_zero_gaussian_triplet
import Theorems.hex_15.hex_7b.Thm_Kyprianou_Ch08_StageB_time_minus_subordinator_source_bounded_variation
import Theorems.hex_fc.hex_ae.Thm_Kyprianou_Ch08_StageB_half_stable_difference_laplace_and_nonmonotone
import Theorems.hex_e8.hex_f6.Thm_Kyprianou_Ch08_StageB_half_stable_source_exact_parameters
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The unit-time half-stable difference has an exact Chapter 8
bounded-variation model, with scale family, largest zero root two,
right derivative one half, and physical drift one. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ)
    (hS : IsHalfStableSubordinator P S) (hM : ∀ t, Measurable (S t)) :
    ∃ (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
      D.X = (fun (t : ℝ≥0) w => (t : ℝ) - S t w) ∧
      HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure ∧
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ ∧
      HasSourceScaleFamily ψ W ∧ (∀ β : ℝ, 0 ≤ β → ψ β = β - Real.sqrt (2 * β)) ∧
      Phi ψ 0 = 2 ∧ selectedRightSlope ψ (Phi ψ 0) = 1/2 ∧
      bvDrift (-D.triplet.drift) D.triplet.levyMeasure = 1 := by
  obtain ⟨hL, hNot⟩ := half_stable_difference_laplace_and_nonmonotone P S hS hM
  obtain ⟨b, ν, hT, hν, hsm⟩ := real_subordinator_zero_gaussian_triplet P S hS.1 hM
    (hS.2.1.mono fun w hw => hw.2)
  obtain ⟨D, hX, hBV⟩ := time_minus_subordinator_source_bounded_variation P S hS.1 hM b ν hT hν hsm hNot
  obtain ⟨ψ, W, hψ, hW, _⟩ := source_result8_1_v2 Ω P D
  have hEq (β : ℝ) (hβ : 0 ≤ β) : ψ β = β - Real.sqrt (2 * β) := by
    have hval := (hψ β 1 hβ (by norm_num)).2
    change ψ β = Real.log (∫ w, Real.exp (β * D.X 1 w) ∂P) / ((1 : ℝ≥0) : ℝ) at hval
    rw [hX, (hL β 1 hβ).2] at hval
    simpa [Real.log_exp] using hval
  obtain ⟨hPhi, hSlope, hd⟩ := half_stable_source_exact_parameters P D ψ hψ hBV hEq
  exact ⟨D, ψ, W, hX, hBV, hψ, hW, hEq, hPhi, hSlope, hd⟩
