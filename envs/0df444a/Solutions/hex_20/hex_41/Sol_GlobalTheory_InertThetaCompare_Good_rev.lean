-- Prove2me | solution 1 for GlobalTheory.InertThetaCompare.Good.rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:40:21.962155+00:00
-- url     : https://prove2.me/submissions/76081f16-d162-4060-a2bf-58039da33b56

import Mathlib
import Definitions.hex_25.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertPlaceSetting
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SphericalThetaInertPlaces
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Theorems.hex_cd.hex_06.Thm_GlobalTheory_DualDivU_getD_dualLab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.InertThetaCompare
namespace GlobalTheory.InertThetaCompare
namespace Good
theorem _root_.solution {n : ℕ} {d : List ℤ} (h : Good n d) (i : Fin n) : d.getD i.rev.1 0 = -d.getD i.1 0 := by
  have := GlobalTheory.DualDivU.getD_dualLab d h.1 i
  rw [h.2.2] at this
  rw [this, neg_neg]
end Good
end GlobalTheory.InertThetaCompare
