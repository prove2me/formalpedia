-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.natDegree_infPolynomial_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:36:58.048198+00:00
-- url     : https://prove2.me/submissions/91620c7d-cb38-40e8-9f91-7946b3c4d7cf

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts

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
theorem _root_.solution : (C (C W.a₂ * X) * Y ^ 2 + C (C W.a₄ * X ^ 2 - C W.a₁ * X) * Y +
    C (C W.a₆ * X ^ 3 - C W.a₃ * X ^ 2 - X) : R[X][Y]).degree < 3 := by
  compute_degree!
end GroundTheory.Arith.Modular.Weierstrass
