-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ord_inv_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:37:44.420774+00:00
-- url     : https://prove2.me/submissions/4a359209-08c9-4d3c-aab7-b51145c37fc3

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (Z : PrimeDivisor X) (g : (X.functionField)ˣ) :
    Z.ord ((g⁻¹ : (X.functionField)ˣ) : X.functionField) = - Z.ord (g : X.functionField) := by
  have h := Z.ord_mul (Units.ne_zero g) (Units.ne_zero g⁻¹)
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, PrimeDivisor.ord_one] at h
  omega
end GroundTheory.Arith.SchemeCoh
