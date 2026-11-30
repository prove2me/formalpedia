-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.vv_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:51:44.741465+00:00
-- url     : https://prove2.me/submissions/da3199fd-7af0-44cc-a82c-bec5b62d40c0

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable (k : Type) [Field k]
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution : vv k ≠ 0 := by unfold vv; exact HahnSeries.single_ne_zero one_ne_zero
end GlobalTheory.PhiGam.Model
