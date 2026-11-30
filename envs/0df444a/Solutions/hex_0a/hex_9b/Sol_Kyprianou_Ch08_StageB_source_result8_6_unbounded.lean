-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_result8_6_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T17:50:19.86623+00:00
-- url     : https://prove2.me/submissions/953968e1-a275-40bb-b259-f968a38cc833

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_a0.hex_24.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded
import Theorems.hex_94.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_bv
import Theorems.hex_f0.hex_b1.Thm_Kyprianou_Ch08_StageB_source_scale_origin_discount_invariant
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

open Kyprianou.Ch08
open Kyprianou.Ch08.StageB

/-- Kyprianou (2006), Chapter 8 Lemma 8.6, unbounded-variation half.

    The dichotomy is recovered from three results already Proved on the platform:

    * `source_result8_6_zero_discount_v3_unbounded` gives `W 0 0 = 0` in the
      unbounded-variation regime;
    * `source_result8_6_zero_discount_v3_bv` gives, in the bounded-variation
      regime, `0 < bvDrift (-D.triplet.drift) D.triplet.levyMeasure` and
      `W 0 0 = (bvDrift (-D.triplet.drift) D.triplet.levyMeasure)⁻¹`;
    * `source_scale_origin_discount_invariant` gives `W q 0 = W 0 0` for every
      `q ≥ 0`, so the zero-discount origin value governs the whole family.

    Hence `W q 0 = 0` holds exactly when the triplet is not of bounded
    variation. -/
theorem solution :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ q : ℝ, 0 ≤ q →
        ((W q 0 = 0) ↔
          ¬ HasBoundedVariationTriplet
              D.gaussianCoefficient D.triplet.levyMeasure) := by
  intro Ω mΩ P hP D ψ W hψ hW q hq
  constructor
  · intro hzero
    intro hbv
    obtain ⟨hpos, hval⟩ :=
      source_result8_6_zero_discount_v3_bv Ω P D ψ W hψ hW hbv
    have hinv : W q 0 = W 0 0 :=
      source_scale_origin_discount_invariant ψ W hW q hq
    have hne : W 0 0 ≠ 0 := by
      rw [hval]
      exact ne_of_gt (inv_pos.mpr hpos)
    exact hne (hinv.symm.trans hzero)
  · intro hnbv
    have hzero : W 0 0 = 0 :=
      source_result8_6_zero_discount_v3_unbounded Ω P D ψ W hψ hW hnbv
    have hinv : W q 0 = W 0 0 :=
      source_scale_origin_discount_invariant ψ W hW q hq
    rw [hinv]
    exact hzero
