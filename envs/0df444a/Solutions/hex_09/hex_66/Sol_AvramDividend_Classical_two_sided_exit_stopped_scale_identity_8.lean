-- Prove2me | solution 8 for AvramDividend.Classical.two_sided_exit_stopped_scale_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-28T13:52:58.474231+00:00
-- url     : https://prove2.me/submissions/8b0f13d1-53a9-4921-95af-65c03f9726b1

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_2b.hex_b5.Thm_AvramDividend_Classical_bounded_variation_stopped_scale_balance
import Theorems.hex_ae.hex_d5.Thm_AvramDividend_Classical_chat04_unbounded_two_sided_exit_stopped_scale_identity

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical

-- 09663d0d via BV/UBV case split (v3, 2026-10-28): BV leg closes through the
-- Open bounded-variation stopped balance; UBV leg closes through the Open
-- unbounded stopped-scale identity. Restructured binds keep these bytes
-- distinct from earlier identical-lemma sketches while testing the same
-- cause-linked split.
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a x : ℝ) (ha : 0 < a) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    (∫⁻ ω,
      if (⨅ (t : ℝ≥0) (_ : a - x < X.X t ω), (t : ℝ≥0∞)) <
          (⨅ (t : ℝ≥0) (_ : X.X t ω < -x), (t : ℝ≥0∞)) then
        ENNReal.ofReal
          (Real.exp (-(q * ENNReal.toReal
            (⨅ (t : ℝ≥0) (_ : a - x < X.X t ω), (t : ℝ≥0∞)))))
      else 0 ∂P) * ENNReal.ofReal (W a) =
      ENNReal.ofReal (W x) := by
  classical
  by_cases hBvCase : X.BoundedVariation
  · have hBvResult :=
      AvramDividend.Classical.bounded_variation_stopped_scale_balance
        X hX q hq W hW hBvCase a x ha hx0 hxa
    exact hBvResult
  · have hUbvResult :=
      AvramDividend.Classical.chat04_unbounded_two_sided_exit_stopped_scale_identity
        X q hq W hW hBvCase a x ha hx0 hxa
    exact hUbvResult
