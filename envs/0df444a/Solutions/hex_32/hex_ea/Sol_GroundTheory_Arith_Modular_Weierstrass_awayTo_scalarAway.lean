-- Prove2me | solution 1 for GroundTheory.Arith.Modular.Weierstrass.awayTo_scalarAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:49:17.249642+00:00
-- url     : https://prove2.me/submissions/c950b464-7534-47df-b183-aca05d5d3c89

import Mathlib
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj
import Definitions.hex_07.hex_72.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassChartIso
import Theorems.hex_f3.hex_38.Thm_GroundTheory_Arith_Modular_Weierstrass_val_scalarAway


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
attribute [local instance] MvPolynomial.gradedAlgebra
open GroundTheory.Arith.Modular.Weierstrass
open MvPolynomial HomogeneousLocalization
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Modular.Weierstrass
theorem _root_.solution {j : Fin 3} {T : Type u} [CommRing T] (ψ : MvPolynomial (Fin 3) R →+* T)
    (hψ1 : ψ (X j) = 1) (hψF : ψ W.toProjective.polynomial = 0) (r : R) :
    awayTo W ψ hψ1 hψF (scalarAway W j r) = ψ (C r) := by
  simp only [awayTo, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_scalarAway]
  rw [Localization.awayLift, IsLocalization.Away.lift_eq]
  rfl
end GroundTheory.Arith.Modular.Weierstrass
