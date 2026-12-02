-- Prove2me | solution 1 for Besicovitch.openConvexHull_mem_badConvexSets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:43.110957+00:00
-- url     : https://prove2.me/submissions/932b526c-7bf3-4dae-8fe8-fc40a8e382a3

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Theorems.hex_b0.hex_13.Thm_Besicovitch_convex_openConvexHull
public import Theorems.hex_97.hex_c2.Thm_Besicovitch_ediam_openConvexHull
public import Theorems.hex_09.hex_d0.Thm_Besicovitch_isOpen_openConvexHull
public import Theorems.hex_07.hex_0c.Thm_Besicovitch_subset_openConvexHull


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
namespace Besicovitch
theorem _root_.solution {mu : Measure E}
    {F U : Set E}
    {alpha tau : ℝ} (halpha_tau : alpha ≤ tau) (hU_open : IsOpen U)
    (hUF : (U ∩ F).Nonempty)
    (hleakage : ENNReal.ofReal tau * Metric.ediam U < mu (U \ F)) :
    openConvexHull U ∈ badConvexSets mu F alpha := by
  have hsubset : U ⊆ openConvexHull U := subset_openConvexHull hU_open
  refine ⟨isOpen_openConvexHull U, convex_openConvexHull U, ?_, ?_⟩
  · exact hUF.mono (inter_subset_inter hsubset Subset.rfl)
  calc
    ENNReal.ofReal alpha * Metric.ediam (openConvexHull U) =
        ENNReal.ofReal alpha * Metric.ediam U := by rw [ediam_openConvexHull hU_open]
    _ ≤ ENNReal.ofReal tau * Metric.ediam U := by
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal halpha_tau) _
    _ < mu (U \ F) := hleakage
    _ ≤ mu (openConvexHull U \ F) :=
      measure_mono (sdiff_subset_sdiff hsubset Subset.rfl)
end Besicovitch
