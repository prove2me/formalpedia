-- Prove2me | solution 2 for DiscreteTiling.TileSetCard.smul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:35:06.603505+00:00
-- url     : https://prove2.me/submissions/4dda4c64-bfa9-4e0d-9cec-0b4c19ed01ee

module
public import Definitions.hex_cb.hex_9c.Def_AM_Mathlib_Combinatorics_Tiling_TileSet
public import Mathlib.SetTheory.Cardinal.Basic
public import Definitions.hex_81.hex_cc.Def_AM_Mathlib_Combinatorics_Tiling_TileSetCard
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Cardinal Pointwise
variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ E F : Type*}
universe u v
variable {ιᵤ ιᵤ' : Type u} [EquivLike E ιᵤ' ιᵤ] [FunLike F ιᵤ' ιᵤ] [EmbeddingLike F ιᵤ' ιᵤ]
open DiscreteTiling.TileSetCard
attribute [coe] tilesCard
theorem solution (g : G) (t : TileSetCard ps) (pt : PlacedTile ps) : (g • t) pt = t (g⁻¹ • pt) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
