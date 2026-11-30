-- Prove2me | solution 1 for ExoticMean.Counterexample.measure_ne_top_of_subset_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:55.630409+00:00
-- url     : https://prove2.me/submissions/8d8ecb61-9468-404e-964d-792a4fdd53fc

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_79.hex_22.Thm_ExoticMean_Counterexample_cell_measure_ne_top

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
namespace ExoticMean.Counterexample
theorem _root_.solution {A : Set ℝ} (hA : A ⊆ cell) : volume A ≠ ∞ :=
  ne_top_of_le_ne_top cell_measure_ne_top (measure_mono hA)
end ExoticMean.Counterexample
