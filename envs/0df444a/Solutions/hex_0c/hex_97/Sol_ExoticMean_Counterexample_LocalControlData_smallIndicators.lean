-- Prove2me | solution 1 for ExoticMean.Counterexample.LocalControlData.smallIndicators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:57.926632+00:00
-- url     : https://prove2.me/submissions/cce7f9ea-f903-462c-87ee-e7a079a1d038

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_8a.hex_b9.Thm_ExoticMean_PeriodicSet_mean_indicator
public import Theorems.hex_32.hex_18.Thm_ExoticMean_exists_small_periodic_open


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization
namespace ExoticMean.Counterexample
namespace LocalControlData
theorem _root_.solution
    {m : LinftyPer →L[ℝ] ℝ} (D : LocalControlData m)
    (h1 : m one = 1) (hV : ∀ v ∈ vanishingOnDenseOpen, m v = 0) :
    SmallIndicators D.system := by
  intro ε hε
  obtain ⟨O, hOo, hOd, hμ⟩ := exists_small_periodic_open ε hε
  refine ⟨O.carrier ∩ cell, O.measurable.inter cell_measurable,
    inter_subset_right, hμ, ?_⟩
  change D.phi 1 _ = 1
  rw [D.phi_apply 1 (by norm_num), D.periodic_test]
  exact O.mean_indicator m h1 hV hOo hOd
end LocalControlData
end ExoticMean.Counterexample
