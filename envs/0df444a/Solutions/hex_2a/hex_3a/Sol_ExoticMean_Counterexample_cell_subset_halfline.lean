-- Prove2me | solution 1 for ExoticMean.Counterexample.cell_subset_halfline
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:10.481339+00:00
-- url     : https://prove2.me/submissions/55fe4fb0-7c4b-4419-ad1e-a301c3e57d94

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
namespace ExoticMean.Counterexample
theorem _root_.solution : cell ⊆ Ici (0 : ℝ) := fun _ hx => hx.1.le
end ExoticMean.Counterexample
