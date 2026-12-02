-- Prove2me | solution 1 for Besicovitch.exists_densityPoint_not_mem_sevenDiameterThickening
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:51.001051+00:00
-- url     : https://prove2.me/submissions/c86a0add-6d35-4a7d-9610-22b175962208

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
public import Theorems.hex_c4.hex_9f.Thm_Besicovitch_IsStraightMeasure_ae_exists_scale_measure_closedBall_lt
public import Theorems.hex_6a.hex_7a.Thm_Besicovitch_isOpen_diameterThickening
public import Theorems.hex_8b.hex_cd.Thm_Besicovitch_measure_iUnion_sevenDiameterThickening_lt
public import Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
attribute [local simp] Besicovitch.mem_badConvexSets



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
theorem _root_.solution
    {mu : Measure E}
    [IsFiniteMeasure mu] (hmu : IsStraightMeasure mu) {F : Set E}
    (hF : MeasurableSet F) {alpha : ℝ} (halpha : 0 < alpha)
    {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha)
    (hcountable : chosen.Countable) (hdisjoint : chosen.PairwiseDisjoint id)
    (houtside : mu Fᶜ < ENNReal.ofReal (alpha / 15) * mu F) {k : ℝ} (hk : 0 < k) :
    ∃ z ∈ F,
      (∀ V : chosen, z ∉ diameterThickening 7 (V : Set E)) ∧
      ∃ scale : ℝ, 0 < scale ∧ ∀ r : ℝ, 0 < r → r < scale →
        mu (Metric.ball z r \ F) < ENNReal.ofReal (k * r) := by
  let U := ⋃ V : chosen, diameterThickening 7 (V : Set E)
  have hU_open : IsOpen U := isOpen_iUnion fun V ↦
    isOpen_diameterThickening 7 (V : Set E)
  have hmeasure : mu U < mu F :=
    measure_iUnion_sevenDiameterThickening_lt hmu hF halpha hchosen hcountable
      hdisjoint houtside
  have hremaining_ne : mu (F \ U) ≠ 0 := by
    intro hzero
    have hdecomposition := measure_sdiff_add_inter (μ := mu) F hU_open.measurableSet
    rw [hzero, zero_add] at hdecomposition
    have hle : mu F ≤ mu U := by
      rw [← hdecomposition]
      exact measure_mono inter_subset_right
    exact (not_le_of_gt hmeasure) hle
  have hstraight : IsStraightMeasure (mu.restrict F) :=
    fun s hs ↦ (Measure.restrict_apply_le _ _).trans (hmu s hs)
  have hsingular : mu.restrict Fᶜ ⟂ₘ mu.restrict F := by
    refine ⟨F, hF, ?_, ?_⟩ <;> simp [Measure.restrict_apply, hF, hF.compl]
  have hae := hstraight.ae_exists_scale_measure_closedBall_lt hsingular hk
  have hae_remaining : ∀ᵐ z ∂mu.restrict (F \ U),
      ∃ scale : ℝ, 0 < scale ∧ ∀ r : ℝ, 0 < r → r < scale →
        (mu.restrict Fᶜ) (Metric.closedBall z r) < ENNReal.ofReal (k * r) :=
    ae_mono (Measure.restrict_mono sdiff_subset le_rfl) hae
  obtain ⟨z, hz, hzdensity⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hremaining_ne hae_remaining
  obtain ⟨scale, hscale, hsmall⟩ := hzdensity
  refine ⟨z, hz.1, ?_, scale, hscale, ?_⟩
  · intro V hzV
    exact hz.2 (mem_iUnion_of_mem V hzV)
  · intro r hr hrs
    apply lt_of_le_of_lt ?_ (hsmall r hr hrs)
    rw [Measure.restrict_apply measurableSet_closedBall]
    exact measure_mono fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
end Besicovitch
