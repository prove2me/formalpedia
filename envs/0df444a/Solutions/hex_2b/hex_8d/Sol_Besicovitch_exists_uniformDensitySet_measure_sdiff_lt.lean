-- Prove2me | solution 1 for Besicovitch.exists_uniformDensitySet_measure_sdiff_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:28.153882+00:00
-- url     : https://prove2.me/submissions/65be982f-ad72-4e17-bf5a-368bb89b9226

module
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
public import Definitions.hex_d8.hex_68.Def_Besicovitch_Measure_UniformDensityCompact
public import Theorems.hex_92.hex_e5.Thm_Besicovitch_monotone_uniformDensitySet
public import Theorems.hex_79.hex_7e.Thm_Besicovitch_exists_mem_uniformDensitySet_of_lt_lowerOneDensity
public import Theorems.hex_05.hex_d6.Thm_Besicovitch_measurableSet_uniformDensitySet


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable [BorelSpace X]
variable [SecondCountableTopology X]
namespace Besicovitch
theorem _root_.solution
    {A : Set X} (hA : MeasurableSet A)
    {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (hdensity : ∀ᵐ x ∂μH[1].restrict A,
      ENNReal.ofReal gamma < lowerOneDensity A x)
    (hfinite : μH[1] A ≠ ∞)
    {epsilon : ℝ≥0∞} (hepsilon : 0 < epsilon) :
    ∃ m : ℕ, μH[1] (A \ uniformDensitySet (μH[1].restrict A) A gamma m) < epsilon := by
  letI : IsFiniteMeasure (μH[1].restrict A) := isFiniteMeasure_restrict.mpr hfinite
  let G : ℕ → Set X :=
    fun m ↦ uniformDensitySet (μH[1].restrict A) A gamma m
  have hG_measurable (m : ℕ) : MeasurableSet (G m) :=
    measurableSet_uniformDensitySet _ hA _ _
  have hG_mono : Monotone G := monotone_uniformDensitySet _ _ _
  have hcovered : ∀ᵐ x ∂μH[1].restrict A, x ∈ ⋃ m, G m := by
    filter_upwards [ae_restrict_mem hA, hdensity] with x hxA hxDensity
    obtain ⟨m, hm⟩ :=
      exists_mem_uniformDensitySet_of_lt_lowerOneDensity hxA hgamma hxDensity
    exact mem_iUnion.2 ⟨m, hm⟩
  have hnull : μH[1] (⋂ m, A \ G m) = 0 := by
    have hnull_restrict : (μH[1].restrict A) (⋂ m, A \ G m) = 0 := by
      rw [← ae_eq_empty]
      refine eventuallyEq_set.2 ?_
      filter_upwards [hcovered] with x hx
      obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      constructor
      · intro hx_inter
        have hxm : x ∈ A \ G m := mem_iInter.1 hx_inter m
        exact (hxm.2 hm).elim
      · simp
    rw [Measure.restrict_apply' hA] at hnull_restrict
    have hinter_subset : (⋂ m, A \ G m) ⊆ A := by
      intro x hx
      have hx0 : x ∈ A \ G 0 := mem_iInter.1 hx 0
      exact hx0.1
    simpa only [inter_eq_self_of_subset_left hinter_subset] using hnull_restrict
  have hanti : Antitone fun m ↦ A \ G m := by
    intro m n hmn x hx
    exact ⟨hx.1, fun hxG ↦ hx.2 (hG_mono hmn hxG)⟩
  have hmeasurable (m : ℕ) : NullMeasurableSet (A \ G m) μH[1] :=
    (hA.diff (hG_measurable m)).nullMeasurableSet
  have hfinite : ∃ m : ℕ, μH[1] (A \ G m) ≠ ∞ := by
    refine ⟨0, ?_⟩
    exact ne_top_of_le_ne_top hfinite (measure_mono sdiff_subset)
  have hinf : (⨅ m, μH[1] (A \ G m)) = 0 := by
    rw [← hanti.measure_iInter hmeasurable hfinite, hnull]
  by_contra h
  push Not at h
  have : epsilon ≤ (⨅ m, μH[1] (A \ G m)) := le_iInf h
  rw [hinf] at this
  exact (not_le_of_gt hepsilon) this
end Besicovitch
