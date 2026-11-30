-- Prove2me | solution 1 for MeasureTheory.nonneg_radial_slice_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:17:26.108224+00:00
-- url     : https://prove2.me/submissions/cd7fe272-9ede-48b2-ac2c-f2a39da1ca98

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical
open MeasureTheory
variable {ι : Type*} [Fintype ι]
namespace MeasureTheory
theorem _root_.solution (i : ι) (t : ℝ) (v : {j : ι // j ≠ i} → ℝ) :
    (∀ j, 0 ≤ (Homeomorph.funSplitAt ℝ i).symm (t - ∑ k, v k, v) j) ↔
      v ∈ posSimplex {j : ι // j ≠ i} t := by
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · simpa [j.property] using h j
    · have H := h i
      simpa using H
  · rintro ⟨hv, hs⟩ j
    by_cases hj : j = i
    · subst j
      simpa using sub_nonneg.mpr hs
    · simpa [hj] using hv ⟨j, hj⟩
end MeasureTheory
