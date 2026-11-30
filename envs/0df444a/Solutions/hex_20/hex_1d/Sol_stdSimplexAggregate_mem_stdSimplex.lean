-- Prove2me | solution 1 for stdSimplexAggregate_mem_stdSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:45:38.792109+00:00
-- url     : https://prove2.me/submissions/58a890f2-e3c4-4898-a559-293493a007ec

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate


attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
variable [CommRing R] [PartialOrder R] [IsOrderedRing R]
theorem _root_.solution {κ : Type*} [Fintype κ]
    {f : ι → κ} {u : ι → R} (hu : u ∈ Convexity.StdSimplex.coordinateSet R ι) :
    stdSimplexAggregate f u ∈ Convexity.StdSimplex.coordinateSet R κ := by
  refine ⟨?_, ?_⟩
  · intro k
    rw [stdSimplexAggregate, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_nonneg (fun i _ => hu.1 i)
  · simp only [stdSimplexAggregate, FunOnFinite.linearMap_apply_apply, ← hu.2]
    exact Finset.sum_fiberwise Finset.univ f u
