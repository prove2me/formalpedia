-- Prove2me | solution 1 for ExoticMean.PeriodicSet.integral_indicator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:49.266136+00:00
-- url     : https://prove2.me/submissions/68d35809-0a0d-4cfe-880d-bca05cf1e860

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Theorems.hex_aa.hex_70.Thm_ExoticMean_PeriodicSet_indicator_ae

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47
open ExoticMean.PeriodicSet
namespace ExoticMean.PeriodicSet
theorem _root_.solution (O : PeriodicSet) :
    integral01 O.indicator = (volume (O.carrier ∩ Ioc (0 : ℝ) 1)).toReal := by
  unfold integral01
  rw [integral_congr_ae (ae_restrict_of_ae O.indicator_ae)]
  rw [MeasureTheory.integral_indicator O.measurable]
  simp [Measure.real, Measure.restrict_apply, O.measurable]
end ExoticMean.PeriodicSet
