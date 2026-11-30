-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.galConj_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:47:34.179367+00:00
-- url     : https://prove2.me/submissions/e3e99fa5-d0e9-4041-ba6d-31c03a645936

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Theorems.hex_ef.hex_23.Thm_GroundTheory_Arith_Abelian_galFFPoint_genericPoint
import Theorems.hex_9f.hex_5b.Thm_GroundTheory_Arith_Abelian_galFFPoint_constPoint
import Theorems.hex_0b.hex_28.Thm_GroundTheory_Arith_Abelian_map_galConj_genericPoint
import Theorems.hex_f0.hex_85.Thm_GroundTheory_Arith_Abelian_algHom_eq_of_map_genericPoint
import Theorems.hex_0c.hex_36.Thm_GroundTheory_Arith_Abelian_map_translate_genericPoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped Polynomial.Bivariate
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] (W₀ : WeierstrassCurve K)
variable [DecidableEq L] [W₀.IsElliptic]
variable [IsAlgClosed L]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (σ : L ≃ₐ[K] L) (R : (W₀.baseChange L).toAffine.Point) :
    galConj W₀ σ (translate (W₀.baseChange L) R) =
      translate (W₀.baseChange L) (galPointsHom K L W₀ σ R) := by
  apply algHom_eq_of_map_genericPoint
  rw [map_galConj_genericPoint, map_translate_genericPoint, map_add, galFFPoint_genericPoint,
    galFFPoint_constPoint, map_translate_genericPoint]
end GroundTheory.Arith.Abelian
