-- Prove2me | solution 2 for DiscreteTiling.TileSetFunction.toVarTileSetFunction_ofLE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:16:55.554941+00:00
-- url     : https://prove2.me/submissions/a4a78f4c-2584-4d44-9fbd-25ec621dc2e6

module
public import Definitions.hex_cb.hex_9c.Def_AM_Mathlib_Combinatorics_Tiling_TileSet
public import Definitions.hex_67.hex_fd.Def_AM_Mathlib_Combinatorics_Tiling_Function_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Pointwise
variable {G X Y ιₚ : Type*} [Group G] [MulAction G X] [MulAction G Y]
universe u
variable {ps : Protoset G X ιₚ} {ιᵤ ιᵤ' : Type u} {ιₜ ιₜ' Eᵤ α β γ : Type*}
variable {H : Subgroup G}
variable [EquivLike Eᵤ ιᵤ' ιᵤ]
open DiscreteTiling.TileSetFunction
variable (Y)
theorem solution (f : TileSetFunction ps α H) {H' : Subgroup G} (h : H' ≤ H) :
    (f.ofLE h).toVarTileSetFunction Y = (f.toVarTileSetFunction Y).ofLE h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
