-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.val_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:37:02.041136+00:00
-- url     : https://prove2.me/submissions/5080a1f3-9cc2-4361-9c68-6c9dbb88ab71

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry DirectSum
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
attribute [local instance] MvPolynomial.gradedAlgebra
open GroundTheory.Arith.Modular.Weierstrass
open MvPolynomial HomogeneousLocalization
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Modular.Weierstrass
theorem _root_.solution (j k : Fin 3) :
    (frac W j k).val = algebraMap (HomRing W) (Localization.Away (var W j)) (var W k) * vinv W j := by
  rw [frac, Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one, vinv,
    IsLocalization.Away.invSelf]
  congr 2
  exact Subtype.ext (pow_one _)
end GroundTheory.Arith.Modular.Weierstrass
