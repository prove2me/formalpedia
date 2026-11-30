-- Prove2me | solution 1 for Gleason.inner_pole_cross_coldest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:31:04.28537+00:00
-- url     : https://prove2.me/submissions/c6ae376e-441f-46cb-98c1-b073935bbfc7

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
public import Theorems.hex_33.hex_02.Thm_Gleason_inner_cross_right
public import Theorems.hex_32.hex_a4.Thm_Gleason_real_inner_eq_dotProduct
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p s : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (p s : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, cross s (coldest p s)⟫_ℝ = 0 := by
  have h : ⟪p, cross s (coldest p s)⟫_ℝ = ⟪coldest p s, cross p s⟫_ℝ := by
    rw [real_inner_eq_dotProduct, real_inner_eq_dotProduct, coe_cross, coe_cross,
      triple_product_permutation (⇑p) (⇑s) (⇑(coldest p s)),
      triple_product_permutation (⇑s) (⇑(coldest p s)) (⇑p)]
  rw [h, coldest, inner_smul_left, inner_sub_left, inner_smul_left, inner_cross_left,
    inner_cross_right]
  simp
end Gleason
