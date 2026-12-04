-- Prove2me | solution 1 for Formalism.L2.SG.TermTieOf.toRec_ptOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:18:14.516016+00:00
-- url     : https://prove2.me/submissions/02a396e9-c0ba-441c-b6f5-a0a7fc5d16e2

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Theorems.hex_de.hex_ab.Thm_Formalism_L2_SG_TermTieOf_toRec_relevant
import Theorems.hex_9b.hex_db.Thm_Formalism_L2_SG_TermTieOf_toRec_atPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (W : WittDat X) (Y : Formalism.L2.SG.Full.Full X)
variable {W Y}
variable (W Y)
variable {W Y}
namespace Formalism.L2.SG.TermTieOf
theorem _root_.solution (hL : LatIso D) {u u' : D.what₂.Word} (t : RT Y u u') :
    Formalism.L2.SG.PairVal.ptOf (toRec W Y t) = Formalism.L2.SG.PairVal.ptOf t := by
  unfold Formalism.L2.SG.PairVal.ptOf
  have e : (fun w => (toRec W Y t).atPt w ∧ (toRec W Y t).relevant) = (fun w => t.atPt w ∧ t.relevant) := by
    funext w
    rw [toRec_atPt hL, toRec_relevant hL]
  rw [e]
end Formalism.L2.SG.TermTieOf
