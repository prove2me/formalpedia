-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.ordPoint_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:04:54.647365+00:00
-- url     : https://prove2.me/submissions/4fe8fca2-1079-4ade-9c95-f7dda075e05b

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_4d.hex_5b.Thm_GroundTheory_Arith_Abelian_ordPoint_mul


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
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
variable (E)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (P : E.toAffine.Point) {f g : E.toAffine.FunctionField} (hf : f ≠ 0)
    (hg : g ≠ 0) : ordPoint E P (f / g) = ordPoint E P f - ordPoint E P g := by
  have := ordPoint_mul E P (div_ne_zero hf hg) hg
  rw [div_mul_cancel₀ f hg] at this
  linarith
end GroundTheory.Arith.Abelian
