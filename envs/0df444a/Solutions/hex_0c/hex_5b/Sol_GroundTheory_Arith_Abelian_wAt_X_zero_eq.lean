-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.wAt_X_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:58:51.521053+00:00
-- url     : https://prove2.me/submissions/14fbac13-bb3f-462b-8462-3ae5b4d7df74

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution : wAt W (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) =
    addSlope W * MvPowerSeries.X 0 + addIntercept W := by
  rw [addIntercept]; ring
end GroundTheory.Arith.Abelian
