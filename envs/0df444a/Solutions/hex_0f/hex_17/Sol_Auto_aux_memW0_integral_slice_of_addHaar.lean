-- Prove2me | solution 1 for Auto.aux_memW0_integral_slice_of_addHaar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:08:05.14535+00:00
-- url     : https://prove2.me/submissions/cf1f02fe-9ab8-4960-9c0e-2bf5487e7b90

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_b7.hex_55.Thm_Auto_aux_continuous_integral_slice_of_addHaar
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_62.hex_7e.Thm_Auto_MemW0_aux_mem_wienerEnvelope
public import Theorems.hex_c7.hex_83.Thm_Auto_aux_norm_le_wienerEnvelope_of_mem_closedBall
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg
public import Theorems.hex_80.hex_87.Thm_Auto_continuous_wienerEnvelope


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {E F K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [SFinite (volume : Measure E)]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ProperSpace F]
    [MeasureSpace F] [BorelSpace F] [SFinite (volume : Measure F)]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {f : E × F → K} (hf : MemW0 f) :
    MemW0 (fun u : E => ∫ v, f (u, v)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (E × F)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let F₀ : E × F → ℝ := wienerEnvelope f 1
  have hF₀ : MemW0 F₀ := hf.aux_mem_wienerEnvelope zero_le_one
  have hF₀_slice (u : E) : Integrable (fun v => F₀ (u, v)) :=
    aux_memW0_integrable_of_addHaar (hF₀.aux_memW0_slice_of_addHaar u)
  have hf_slice (u : E) : Integrable (fun v => f (u, v)) :=
    aux_memW0_integrable_of_addHaar (hf.aux_memW0_slice_of_addHaar u)
  have hcont : Continuous (fun u : E => ∫ v, f (u, v)) :=
    aux_continuous_integral_slice_of_addHaar hf
  refine ⟨hcont, ?_⟩
  have hH : Integrable (fun u : E => ∫ v, F₀ (u, v)) := hf.2.integral_prod_left
  refine hH.mono_nonneg (continuous_wienerEnvelope hcont 1).aestronglyMeasurable
    (ae_of_all _ fun u => aux_wienerEnvelope_nonneg hcont zero_le_one u)
    (ae_of_all _ fun u => ?_)
  unfold wienerEnvelope
  apply csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
  rintro _ ⟨w, hw, rfl⟩
  change ‖∫ v, f (u + w, v)‖ ≤ ∫ v, F₀ (u, v)
  calc
    ‖∫ v, f (u + w, v)‖ ≤ ∫ v, ‖f (u + w, v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, F₀ (u, v) := by
      apply integral_mono (hf_slice (u + w)).norm (hF₀_slice u)
      intro v
      change ‖f (u + w, v)‖ ≤ wienerEnvelope f 1 (u, v)
      apply aux_norm_le_wienerEnvelope_of_mem_closedBall hf.1
      apply Metric.mem_closedBall.mpr
      rw [Prod.dist_eq]
      apply max_le
      · simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      · simp
end Auto
