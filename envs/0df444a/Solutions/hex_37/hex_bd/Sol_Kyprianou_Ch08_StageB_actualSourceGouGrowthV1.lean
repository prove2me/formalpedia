-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualSourceGouGrowthV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:46:20.098819+00:00
-- url     : https://prove2.me/submissions/d5e072e5-5a35-4031-ab48-48546ec2fcb3

import Definitions.hex_2e.hex_4a.Def_Kyprianou_Ch08_OriginDriftSign_v3
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_bd.hex_50.Thm_Kyprianou_Ch08_StageB_scaleOriginGivesLargeSlopeV1
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (b : ℝ) (hb : 0 < b)
    (hCase : ¬ HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure ∨
      (HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure ∧
        b < bvDrift (-D.triplet.drift) D.triplet.levyMeasure)) :
    ∀ᶠ θ : ℝ in atTop, b <
      tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure θ / θ := by
  let ψ := tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure
  obtain ⟨ψ₀,W,hψ₀,hW,_⟩ := source_result8_1_v2 Ω P D
  have hEq (v : ℝ) (hv : 0 ≤ v) : ψ₀ v = ψ v := by
    have h := (hψ₀ v 1 hv zero_lt_one).2
    have hm := (source_result81_law_positive_mgf Ω P D 1 v hv).2
    change ψ₀ v = Real.log (∫ w, Real.exp (v*D.X 1 w) ∂P)/(1 : ℝ) at h
    rw [h, hm, NNReal.coe_one,one_mul,Real.log_exp,div_one]
  have hz := source_result8_6_v3 Ω P D ψ₀ W hψ₀ hW 0 le_rfl
  have hWb : W 0 0 < b⁻¹ := by
    rcases hCase with hU | ⟨hBV,hbD⟩
    · rw [hz.1.mpr hU]
      exact inv_pos.mpr hb
    · rw [(hz.2 hBV).2]
      simpa only [one_div] using one_div_lt_one_div_of_lt hb hbD
  have hD := (sourceUpperPassageTransformV1 Ω P D ψ₀ hψ₀).1 0 le_rfl
  filter_upwards [scaleOriginGivesLargeSlopeV1 ψ₀ (W 0) (hW 0 le_rfl) hD b hb hWb,
    eventually_ge_atTop (0 : ℝ)] with θ hθ h0
  change b < ψ θ / θ
  rwa [← hEq θ h0]
