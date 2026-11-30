-- Prove2me | Definitions.hex_7c.hex_3f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_SigmaFiniteInverseAbsDensity
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_SigmaFiniteInverseAbsDensity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:43:21.123623+00:00
-- url     : https://prove2.me/theorems/7c3f4ca5-426a-5840-8c5c-9535c8d437ce
-- title:
--   Sigma Finite Inverse Abs Density
-- statement:
--   Definitions and structural lemmas for Sigma Finite Inverse Abs Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/SigmaFiniteInverseAbsDensity.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace UpperTheory.Esk.UnipotentIntegrandLemmas
abbrev Y1 : Type := {y : ℝ // y ≠ 0}
def nu1 : Measure Y1 := (Measure.comap Subtype.val volume).withDensity fun y => ENNReal.ofReal (1 / |y.1|)
def scl (t : ℝ) (ht : t ≠ 0) (y : Y1) : Y1 := ⟨t * y.1, mul_ne_zero ht y.2⟩
theorem measurableSet_ne : MeasurableSet {y : ℝ | y ≠ 0} := by
  exact (measurableSet_singleton (0 : ℝ)).compl
theorem measurableEmbedding_val : MeasurableEmbedding (Subtype.val : Y1 → ℝ) := by
  exact MeasurableEmbedding.subtype_coe (s := {y : ℝ | y ≠ 0}) measurableSet_ne
theorem map_withDensity_comp_of_measurableEmbedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : MeasurableEmbedding f) (μ : Measure α) (g : β → ENNReal) :
    Measure.map f (μ.withDensity fun x => g (f x)) = (Measure.map f μ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, hf.restrict_map, hf.lintegral_map]
theorem map_val_inverse_abs_density_eq :
    Measure.map Subtype.val nu1 = (volume : Measure ℝ).withDensity fun y => ENNReal.ofReal (1 / |y|) := by
  have hr : Set.range (Subtype.val : Y1 → ℝ) = {0}ᶜ := by
    ext x
    simp
  have h0 : Measure.map (Subtype.val : Y1 → ℝ) (Measure.comap Subtype.val volume) = volume := by
    rw [measurableEmbedding_val.map_comap, hr]
    exact Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton 0))
  unfold nu1
  rw [map_withDensity_comp_of_measurableEmbedding measurableEmbedding_val _ (fun y : ℝ => ENNReal.ofReal (1 / |y|)), h0]
instance sigmaFinite_inverse_abs_density : SigmaFinite nu1 :=
  SigmaFinite.of_map nu1 measurableEmbedding_val.measurable.aemeasurable (by rw [map_val_inverse_abs_density_eq]; infer_instance)
end UpperTheory.Esk.UnipotentIntegrandLemmas


