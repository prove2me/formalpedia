-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.galFF_symm_genX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:05.535991+00:00
-- url     : https://prove2.me/submissions/9eec872b-b196-4cf9-8db0-84805d2eb44e

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Theorems.hex_0a.hex_dc.Thm_GroundTheory_Arith_Abelian_galFF_genX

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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (σ : L ≃ₐ[K] L) :
    (galFF W₀ σ).symm (genX (W₀.baseChange L)) = genX (W₀.baseChange L) := by
  rw [RingEquiv.symm_apply_eq, galFF_genX]
end GroundTheory.Arith.Abelian
