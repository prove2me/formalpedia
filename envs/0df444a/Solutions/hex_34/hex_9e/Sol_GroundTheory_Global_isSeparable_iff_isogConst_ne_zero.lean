-- Prove2me | solution 1 for GroundTheory.Global.isSeparable_iff_isogConst_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:36:38.519777+00:00
-- url     : https://prove2.me/submissions/cae3bf31-c58e-4bf0-98fe-a1e0f3f8dc3a

import Mathlib
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Theorems.hex_be.hex_39.Thm_GroundTheory_Global_algebraMap_isogConst
import Theorems.hex_8f.hex_94.Thm_GroundTheory_Global_isSeparable_iff_isogCoeff_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') :
    φ.IsSeparable ↔ isogConst φ ≠ 0 := by
  rw [isSeparable_iff_isogCoeff_ne_zero, ← algebraMap_isogConst, ne_eq, ne_eq,
    map_eq_zero_iff _ (algebraMap F E.toAffine.FunctionField).injective]
end GroundTheory.Global
