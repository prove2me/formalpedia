-- Prove2me | solution 2 for DiscreteTiling.TileSet.isTiling_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:40.44758+00:00
-- url     : https://prove2.me/submissions/2276d230-eb0f-41ed-b717-710fb4c157f1

module
public import Definitions.hex_e5.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Function_Disjoint
public import Definitions.hex_92.hex_b8.Def_AM_Mathlib_Combinatorics_Tiling_Function_Union
public import Definitions.hex_71.hex_c7.Def_AM_Mathlib_Combinatorics_Tiling_Function_Tiling
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Pointwise
variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ : Type*}
open DiscreteTiling.TileSet
theorem solution {t : TileSet ps ιₜ} : t.IsTiling ↔
    (Pairwise fun i j ↦ Disjoint (t i : Set X) (t j)) ∧ (⋃ i, (t i : Set X)) = Set.univ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
