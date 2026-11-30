-- Prove2me | solution 1 for Convexity.StdSimplex.ae_mem_positiveInterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:51.148762+00:00
-- url     : https://prove2.me/submissions/1fd1195e-d4d5-4e72-9922-8d7bdf1036a5

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Theorems.hex_dc.hex_03.Thm_ProbabilityTheory_ae_mem_stdSimplexInterior
public import Theorems.hex_bd.hex_6d.Thm_Convexity_StdSimplex_measurableEmbedding_coordinates


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Convexity Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]
namespace Convexity.StdSimplex
theorem _root_.solution : ∀ᵐ s ∂(coordinateMeasure (ι := ι)), s ∈ positiveInterior := by
  have h := ProbabilityTheory.ae_mem_stdSimplexInterior (ι := ι)
  rw [← map_coordinates_coordinateMeasure,
    measurableEmbedding_coordinates.ae_map_iff] at h
  exact h.mono (fun _ hs => hs.2)
end Convexity.StdSimplex
