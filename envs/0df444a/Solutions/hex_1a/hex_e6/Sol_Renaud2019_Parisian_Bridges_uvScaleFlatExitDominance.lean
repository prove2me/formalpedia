-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.uvScaleFlatExitDominance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:32.737595+00:00
-- url     : https://prove2.me/submissions/834fd2ac-cb86-404b-8eb9-e6df021c6818

import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_6d.hex_39.Thm_AvramDividend_Classical_unbounded_corrected_exit_scale_identity
import Theorems.hex_63.hex_6c.Thm_AvramDividend_Classical_unbounded_positive_discount_scale_exists_from_zero
import Theorems.hex_05.hex_d3.Thm_AvramDividend_Classical_unbounded_scale_discount_family_continuousOn_nonnegative
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A flat zero-discount unbounded-variation scale makes every upper clock
between two positive abscissae in the flat portion win with full mass. The
positive-discount exit theorem suffices: the discount factor is at most one,
and the scale quotient approaches one continuously at discount zero. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : ¬ L.BoundedVariation) (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W)
    (b a : ℝ) (hb : 0 < b) (hba : b ≤ a) (hWba : W b = W a) (hWa : 0 < W a) :
    1 ≤ ∫⁻ ω, (if twoSidedExitUpTimeCorrected L (a-b) ω <
      twoSidedExitDownTimeCorrected L (-b) ω then 1 else 0 : ℝ≥0∞) ∂P := by
  let E : ℝ≥0∞ := ∫⁻ ω, (if twoSidedExitUpTimeCorrected L (a-b) ω <
      twoSidedExitDownTimeCorrected L (-b) ω then 1 else 0 : ℝ≥0∞) ∂P
  let V (q : ℝ) : ℝ → ℝ := if hq : 0 < q then
    Classical.choose (unbounded_positive_discount_scale_exists_from_zero L hBV W hW q hq) else W
  have hV0 : V 0 = W := by simp [V]
  have hV (q : ℝ) (hq : 0 ≤ q) : IsScaleFunction L q (V q) := by
    rcases hq.eq_or_lt with he | hp
    · rw [←he,hV0]
      exact hW
    · simp only [V,dif_pos hp]
      exact Classical.choose_spec (unbounded_positive_discount_scale_exists_from_zero L hBV W hW q hp)
  have hC := unbounded_scale_discount_family_continuousOn_nonnegative L hBV V hV
  have hlim (x : ℝ) (hx : 0 < x) : Tendsto (fun q => V q x) (𝓝[>] (0:ℝ)) (𝓝 (W x)) := by
    have H := (hC x hx) 0 (show (0:ℝ) ∈ Ici 0 by simp)
    rw [←hV0]
    exact H.mono Ioi_subset_Ici_self
  have hL : Tendsto (fun q => V q b/V q a) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have H := (hlim b hb).div (hlim a (hb.trans_le hba)) hWa.ne'
    rw [hWba,div_self hWa.ne'] at H
    exact H
  have hLE : Tendsto (fun q => ENNReal.ofReal (V q b/V q a)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal hL
  refine le_of_tendsto hLE ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : 0 < q := hq
  rw [←unbounded_corrected_exit_scale_identity L q hq' (V q) (hV q hq'.le) hBV a b
    (hb.trans_le hba) hb.le hba]
  apply lintegral_mono
  intro ω
  dsimp only
  split
  · rw [ENNReal.ofReal_le_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq'.le ENNReal.toReal_nonneg))
  · exact le_rfl
