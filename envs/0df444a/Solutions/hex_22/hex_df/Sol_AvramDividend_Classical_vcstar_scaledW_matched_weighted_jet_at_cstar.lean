-- Prove2me | solution 1 for AvramDividend.Classical.vcstar_scaledW_matched_weighted_jet_at_cstar
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-08T16:56:31.47548+00:00
-- url     : https://prove2.me/submissions/c31de6af-bbbc-4283-9ec7-b525522bf755

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_64.hex_0d.Thm_AvramDividend_Classical_vcstar_scaledW_boundary_smooth_fit

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hc : cstar W < ⊤) (hcpos : 0 < cstar W)
    (h_smooth : 0 < X.σ ∨ X.BoundedVariation ∨ ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) :
    (∀ z : ℝ, z ≤ (cstar W).toReal →
      vcstar W z = (fun z : ℝ => divE (W z) (scaleDeriv W (cstar W).toReal)) z) ∧
    deriv (vcstar W) (cstar W).toReal =
      deriv (fun z : ℝ => divE (W z) (scaleDeriv W (cstar W).toReal)) (cstar W).toReal ∧
    X.σ ^ 2 * iteratedDeriv 2 (vcstar W) (cstar W).toReal =
      X.σ ^ 2 * iteratedDeriv 2 (fun z : ℝ => divE (W z) (scaleDeriv W (cstar W).toReal)) (cstar W).toReal := by
  constructor
  · intro z hz
    by_cases hzneg : z < 0
    · have hWneg : W z = 0 := hW.1 z hzneg
      simp [vcstar, barrierValue, hzneg, hWneg, divE]
    · simp [vcstar, barrierValue, hzneg, hz]
  · exact AvramDividend.Classical.vcstar_scaledW_boundary_smooth_fit
      X hX q hq W hW hc hcpos h_smooth
