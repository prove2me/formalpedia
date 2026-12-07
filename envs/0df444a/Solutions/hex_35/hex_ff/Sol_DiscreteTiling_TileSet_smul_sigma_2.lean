-- Prove2me | solution 2 for DiscreteTiling.TileSet.smul_sigma
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:02.385478+00:00
-- url     : https://prove2.me/submissions/b29f69d3-3d50-4c2e-b710-c9b9517adc05

module
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Combinatorics.Tiling.Tile
public import Mathlib.GroupTheory.GroupAction.Basic
public import Definitions.hex_cb.hex_9c.Def_AM_Mathlib_Combinatorics_Tiling_TileSet
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Pointwise
variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ι ιₜ ιₜ' ιₜ'' ιₜ''' E E' F : Type*} {ιₜι ιₜ'ι : ι → Type*}
variable [EquivLike E ιₜ' ιₜ] [EquivLike E' ιₜ'' ιₜ'] [FunLike F ιₜ' ιₜ] [EmbeddingLike F ιₜ' ιₜ]
open DiscreteTiling.TileSet
attribute [coe] tiles
theorem solution (g : G) (t : (i : ι) → TileSet ps (ιₜι i)) :
    g • TileSet.sigma t = TileSet.sigma (g • t) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
