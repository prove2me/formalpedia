-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.algHom_ext_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:25:25.710038+00:00
-- url     : https://prove2.me/submissions/4c23480a-7185-4d73-8cec-8b6df842e067

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_42.hex_64.Thm_GroundTheory_Arith_Abelian_adjoin_genX_genY


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
omit [DecidableEq F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {L : Type*} [Field L] [Algebra F L]
    {ψ₁ ψ₂ : W.toAffine.FunctionField →ₐ[F] L} (hx : ψ₁ (genX W) = ψ₂ (genX W))
    (hy : ψ₁ (genY W) = ψ₂ (genY W)) : ψ₁ = ψ₂ := by
  have key := IntermediateField.algHom_ext_of_eq_adjoin F
    (S := (⊤ : IntermediateField F W.toAffine.FunctionField)) (adjoin_genX_genY W).symm
    (φ₁ := ψ₁.comp (IntermediateField.val ⊤)) (φ₂ := ψ₂.comp (IntermediateField.val ⊤)) (by
      rintro z (rfl | rfl)
      · exact hx
      · exact hy)
  refine AlgHom.ext fun z => ?_
  exact DFunLike.congr_fun key ⟨z, IntermediateField.mem_top⟩
end GroundTheory.Arith.Abelian
