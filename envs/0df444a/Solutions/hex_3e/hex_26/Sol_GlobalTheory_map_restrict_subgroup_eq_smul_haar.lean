-- Prove2me | solution 1 for GlobalTheory.map_restrict_subgroup_eq_smul_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:25:18.064618+00:00
-- url     : https://prove2.me/submissions/528d0b7d-4c0a-44af-893c-69a3411a0626

import Mathlib
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MapRestrictSubgroupEqCommonSmulHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped ENNReal
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (G : Type) [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (H : Subgroup G) (hH : MeasurableSet (H : Set G)) (hμ : μ H ≠ 0)
    (R : Type) [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
    [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
    (ν : Measure R) [ν.IsHaarMeasure] (ψ : G →* R) (hψ : Measurable ψ)
    (hs : ∀ t, ∃ h ∈ H, ψ h = t) (hf : ∀ t, ∃ W ∈ 𝓝 t, μ ((H : Set G) ∩ ψ ⁻¹' W) ≠ ⊤) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ (μ.restrict H).map ψ = κ • ν ∧ ν.IsMulRightInvariant := by
  set m : Measure R := (μ.restrict H).map ψ with hm
  have happ : ∀ s, MeasurableSet s → m s = μ (ψ ⁻¹' s ∩ H) := by
    intro s hs'
    rw [hm, Measure.map_apply hψ hs', Measure.restrict_apply (hψ hs')]
  have hL : m.IsMulLeftInvariant := by
    rw [← forall_measure_preimage_mul_iff]
    intro t s hs'
    obtain ⟨h, hh, rfl⟩ := hs t
    rw [happ _ hs', happ _ (measurable_const_mul _ hs'), ← measure_preimage_mul μ h (ψ ⁻¹' s ∩ H)]
    congr 1
    ext g
    simp [H.mul_mem_cancel_left hh]
  have hR : m.IsMulRightInvariant := by
    rw [← forall_measure_preimage_mul_right_iff]
    intro t s hs'
    obtain ⟨h, hh, rfl⟩ := hs t
    rw [happ _ hs', happ _ (measurable_mul_const _ hs'),
      ← measure_preimage_mul_right μ h (ψ ⁻¹' s ∩ H)]
    congr 1
    ext g
    simp [H.mul_mem_cancel_right hh]
  have hF : IsLocallyFiniteMeasure m := by
    refine ⟨fun t => ?_⟩
    obtain ⟨W, hW, hW'⟩ := hf t
    refine ⟨interior W, interior_mem_nhds.2 hW, ?_⟩
    rw [happ _ isOpen_interior.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (lt_top_iff_ne_top.2 hW')
    intro g hg
    exact ⟨hg.2, interior_subset (s := W) hg.1⟩
  have h0 : m ≠ 0 := by
    intro h
    have := happ Set.univ MeasurableSet.univ
    rw [h] at this
    apply hμ
    simpa using this.symm
  have hκ := Measure.isMulLeftInvariant_eq_smul m ν
  set c := Measure.haarScalarFactor m ν
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hκ
    exact h0 hκ
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
  have hκ' : m = (c : ℝ≥0∞) • ν := hκ
  refine ⟨c, hc', ENNReal.coe_ne_top, hκ', ?_⟩
  have : ν = (c : ℝ≥0∞)⁻¹ • m := by
    rw [hκ', smul_smul, ENNReal.inv_mul_cancel hc' ENNReal.coe_ne_top, one_smul]
  rw [this]
  infer_instance
end GlobalTheory
