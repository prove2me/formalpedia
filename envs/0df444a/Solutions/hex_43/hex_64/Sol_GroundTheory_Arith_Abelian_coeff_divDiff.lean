-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.coeff_divDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:05:10.813175+00:00
-- url     : https://prove2.me/submissions/aa83759d-5922-4a4d-b1e1-af0e6316af8f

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
theorem _root_.solution (f : PowerSeries R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (divDiff f) = PowerSeries.coeff (d 0 + d 1 + 1) f := rfl
end GroundTheory.Arith.Abelian
