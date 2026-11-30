-- Prove2me | solution 1 for ALCS.tendsto_norm_truncate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:25.139136+00:00
-- url     : https://prove2.me/submissions/fcb260a4-7727-4510-b388-5b90b6c57daa

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Theorems.hex_5e.hex_0d.Thm_ALCS_muPlus_Iio

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
variable {p : ℝ≥0∞}
namespace ALCS
theorem _root_.solution [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : Lp U p muPlus) :
    Tendsto (fun τ => ‖truncate τ u‖) (𝓝 0) (𝓝 0) := by
  -- first in `ℝ≥0∞`, using the absolute continuity of the `L^p` norm
  have hmeas : Tendsto (fun τ : ℝ => ENNReal.ofReal τ) (𝓝 0) (𝓝 0) :=
    ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero
  have hlim : Tendsto (fun τ => eLpNorm ((Set.Iio τ).indicator ⇑u) p muPlus) (𝓝 0) (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    let ε' : ℝ := if ε = ∞ then 1 else ε.toReal
    have hε' : 0 < ε' := by
      by_cases htop : ε = ∞
      · simp [ε', htop]
      · simpa [ε', htop] using ENNReal.toReal_pos hε.ne' htop
    have hε'_le : ENNReal.ofReal ε' ≤ ε := by
      by_cases htop : ε = ∞
      · simp [htop]
      · simp [ε', htop]
    obtain ⟨δ, hδ, hsmall⟩ := (Lp.memLp u).eLpNorm_indicator_le Fact.out hp hε'
    filter_upwards [hmeas.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.2 hδ))] with τ hτ
    exact (hsmall _ measurableSet_Iio (by rw [muPlus_Iio]; exact hτ.le)).trans hε'_le
  -- then take real parts
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  simpa only [truncate, Lp.norm_toLp, Function.comp_def, ENNReal.toReal_zero] using hreal
end ALCS
