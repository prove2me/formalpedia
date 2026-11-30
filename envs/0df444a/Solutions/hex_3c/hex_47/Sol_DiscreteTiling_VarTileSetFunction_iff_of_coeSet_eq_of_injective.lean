-- Prove2me | solution 1 for DiscreteTiling.VarTileSetFunction.iff_of_coeSet_eq_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T06:18:42.010985+00:00
-- url     : https://prove2.me/submissions/33800fd5-4b0a-4385-92d2-6a3288ad2f68

module
public import Definitions.hex_cb.hex_9c.Def_AM_Mathlib_Combinatorics_Tiling_TileSet
public import Definitions.hex_67.hex_fd.Def_AM_Mathlib_Combinatorics_Tiling_Function_Basic
public import Theorems.hex_10.hex_c7.Thm_DiscreteTiling_TileSetFunction_eq_of_coeSet_eq_of_injective
public import Theorems.hex_a6.hex_ee.Thm_DiscreteTiling_VarTileSetFunction_eq_of_coeSet_eq_of_injective
public import Theorems.hex_0c.hex_36.Thm_DiscreteTiling_TileSet_coeSet_sigma
public import Theorems.hex_4f.hex_cf.Thm_DiscreteTiling_TileSet_coeSet_sum
public import Theorems.hex_18.hex_71.Thm_DiscreteTiling_TileSet_coe_sigma
public import Theorems.hex_bf.hex_ec.Thm_DiscreteTiling_TileSet_coe_sum
public import Theorems.hex_f9.hex_be.Thm_DiscreteTiling_TileSet_mem_sum
public import Theorems.hex_00.hex_c7.Thm_DiscreteTiling_TileSet_smul_prod_one
public import Theorems.hex_31.hex_82.Thm_DiscreteTiling_TileSet_smul_prod_refl
public import Theorems.hex_cb.hex_36.Thm_DiscreteTiling_TileSet_symmetryGroup_of_isEmpty
public import Theorems.hex_47.hex_46.Thm_DiscreteTiling_TileSet_symmetryGroup_reindex
public import Theorems.hex_96.hex_c6.Thm_DiscreteTiling_TileSet_symmetryGroup_reindex_of_bijective
attribute [local simp] DiscreteTiling.TileSet.coeSet_sigma
attribute [local simp] DiscreteTiling.TileSet.coeSet_sum
attribute [local simp] DiscreteTiling.TileSet.coe_sigma
attribute [local simp] DiscreteTiling.TileSet.coe_sum
attribute [local simp] DiscreteTiling.TileSet.mem_sum
attribute [local simp] DiscreteTiling.TileSet.smul_prod_one
attribute [local simp] DiscreteTiling.TileSet.smul_prod_refl
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_of_isEmpty
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_reindex
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_reindex_of_bijective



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
open DiscreteTiling.VarTileSetFunction
attribute [coe] toFun
attribute [simp] smul_eq
namespace DiscreteTiling.VarTileSetFunction
theorem _root_.solution (f : VarTileSetFunction Y ps Prop H) {y : Y}
    {t₁ : TileSet ps ιᵤ} {t₂ : TileSet ps ιᵤ'} (h : (t₁ : Set (PlacedTile ps)) = t₂)
    (h₁ : Injective t₁) (h₂ : Injective t₂) : f y t₁ ↔ f y t₂ := by
  simpa using f.eq_of_coeSet_eq_of_injective y h h₁ h₂
end DiscreteTiling.VarTileSetFunction
