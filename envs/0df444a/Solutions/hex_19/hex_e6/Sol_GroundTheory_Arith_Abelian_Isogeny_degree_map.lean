-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.degree_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:15:57.246371+00:00
-- url     : https://prove2.me/submissions/36890b3a-a661-49ad-94ca-ccb1b3ea0f19

import Mathlib
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Theorems.hex_02.hex_61.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_ratEmb_eq_x
import Theorems.hex_bc.hex_6b.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_eq_max_natDegree
import Theorems.hex_54.hex_6b.Thm_GroundTheory_Global_num_denom_div_of_isCoprime
import Theorems.hex_aa.hex_2c.Thm_GroundTheory_Global_ffMap_aeval
import Theorems.hex_c2.hex_36.Thm_GroundTheory_Arith_Abelian_Isogeny_map_x
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_9c.hex_36.Thm_GroundTheory_Global_ffMap_genX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
open scoped Polynomial.Bivariate
universe u
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') :
    (φ.map σ).degree = φ.degree := by
  obtain ⟨r, hr⟩ := φ.exists_ratEmb_eq_x
  have hcop : IsCoprime (r.num.map σ) (r.denom.map σ) := by
    simpa using r.isCoprime_num_denom.map (mapRingHom σ)
  obtain ⟨h1, h2⟩ := num_denom_div_of_isCoprime (r.monic_denom.map σ) hcop
  have hx : ratEmb (E.map σ) (algebraMap _ _ (r.num.map σ) / algebraMap _ _ (r.denom.map σ)) =
      (φ.map σ).x := by
    rw [Isogeny.map_x, ← hr, ratEmb_div]
    conv_rhs => rw [← RatFunc.num_div_denom r]
    rw [ratEmb_div, map_div₀, ffMap_aeval, ffMap_aeval, ffMap_genX]
  rw [φ.degree_eq_max_natDegree hr, (φ.map σ).degree_eq_max_natDegree hx, h1, h2,
    natDegree_map_eq_of_injective σ.injective, natDegree_map_eq_of_injective σ.injective]
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
