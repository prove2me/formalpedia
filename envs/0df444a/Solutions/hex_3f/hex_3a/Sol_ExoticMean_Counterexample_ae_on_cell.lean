-- Prove2me | solution 1 for ExoticMean.Counterexample.ae_on_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:40.084882+00:00
-- url     : https://prove2.me/submissions/c821bf76-f760-4789-b0d5-294c9f6e55dc

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_2a.hex_3a.Thm_ExoticMean_Counterexample_cell_subset_halfline

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
namespace ExoticMean.Counterexample
theorem _root_.solution {p : ℝ → Prop} (hp : ∀ᵐ r ∂muPlus, p r) :
    ∀ᵐ r ∂volume.restrict cell, p r := by
  have h := (ae_restrict_iff' (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))).mp hp
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem cell_measurable] with r hr hrC
  exact hr (cell_subset_halfline hrC)
end ExoticMean.Counterexample
