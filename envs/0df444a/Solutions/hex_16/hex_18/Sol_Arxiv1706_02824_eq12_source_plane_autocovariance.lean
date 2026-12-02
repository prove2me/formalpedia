-- Prove2me | solution 1 for Arxiv1706_02824.eq12_source_plane_autocovariance
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T16:32:30.014362+00:00
-- url     : https://prove2.me/submissions/ff26f3c2-edfd-4b68-b813-9feb1d008a63

import Mathlib
import Definitions.hex_d6.hex_df.Def_Arxiv1706_02824_Basic
import Theorems.hex_e8.hex_35.Thm_Arxiv1706_02824_eq6_intensity_autocovariance
import Theorems.hex_0c.hex_1e.Thm_Arxiv1706_02824_eq8_temporal_incoherent_limit

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ComplexConjugate

open Arxiv1706_02824

theorem solution {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U : ℝ × ℝ → Omega → ℂ) (hU : IsCircularGaussian P U)
    (hmeas : ∀ x : ℝ, Measurable (fun p : ℝ × Omega => U (x, p.1) p.2))
    (W0 : ℝ → ℝ → ℝ → ℂ) (hW : IsCrossSpectralDensity P U W0)
    (S0 : ℝ → ℝ → ℝ) (g0 : ℝ → ℝ → ℂ) (hqh : IsQuasiHomogeneous W0 S0 g0)
    (x1 x2 : ℝ) (hW2 : MemLp (W0 x1 x2) 2) :
    Tendsto (fun T : ℝ => T * intensityAutocov P U T x1 x2) atTop
      (𝓝 (∫ ν : ℝ, S0 ((x1 + x2) / 2) ν ^ 2 * ‖g0 (x1 - x2) ν‖ ^ 2)) := by
  have hlimC := (eq8_temporal_incoherent_limit (W0 x1 x2) (hW x1 x2).1 hW2).1
  have hlimR : Tendsto (fun T : ℝ => ((T : ℂ) * sincSqIntegral (W0 x1 x2) T).re) atTop
      (𝓝 (∫ ν : ℝ, ‖W0 x1 x2 ν‖ ^ 2)) := by
    have h := (Complex.continuous_re.tendsto _).comp hlimC
    simpa [Function.comp_def] using h
  have hnorm_eq : (∫ ν : ℝ, ‖W0 x1 x2 ν‖ ^ 2) =
      ∫ ν : ℝ, S0 ((x1 + x2) / 2) ν ^ 2 * ‖g0 (x1 - x2) ν‖ ^ 2 := by
    congr 1; ext ν
    rw [hqh.2.2 x1 x2 ν, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hqh.1 _ ν), mul_pow]
  rw [hnorm_eq] at hlimR
  refine hlimR.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have h6 := (eq6_intensity_autocovariance P U hU hmeas W0 hW T hT x1 x2).2.2
  rw [← h6, ← Complex.ofReal_mul, Complex.ofReal_re]
