-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.monic_infPolynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:07:36.996057+00:00
-- url     : https://prove2.me/submissions/243ee275-80e5-4f80-9af1-cf178c5df116

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Theorems.hex_0b.hex_77.Thm_GroundTheory_Arith_Modular_Weierstrass_natDegree_infPolynomial_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
open Polynomial Polynomial.Bivariate
open GroundTheory.Arith.Modular.Weierstrass
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Modular.Weierstrass
theorem _root_.solution : (infPolynomial W).Monic := by
  unfold infPolynomial
  rw [add_assoc, add_assoc]
  exact monic_X_pow_add (by simpa [add_assoc] using natDegree_infPolynomial_lt W)
end GroundTheory.Arith.Modular.Weierstrass
