-- Prove2me | solution 1 for Formalism.L2.SG.TermTieOf.toRec_massTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:18:13.702759+00:00
-- url     : https://prove2.me/submissions/51a5af9a-c3c0-40bd-a17f-08bb28d8b664

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf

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
theorem _root_.solution (hW : WRowIso D) {u u' : D.what₂.Word} (t : RT Y u u') :
    Formalism.L2.SG.PairVal.massTerm (toRec W Y t) = Formalism.L2.SG.PairVal.massTerm t := by
  show Formalism.MainNotions.S.wRow D (FlagOfWord W u) (Formalism.HermitianLatticesTheory.gmap (W.δ u) t.lam) / Formalism.MainNotions.S.Cnt.massRows D (FlagOfWord W u) (rowsRec W Y u) =
    Formalism.MainNotions.S.wRow D (X.Fu u) t.lam / Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) (Y.what₂ u)
  rw [← massTot_eq W hW u]
  exact congrArg (· / massTotOf Y W u) (hW (W.δ u) (W.isom u) (X.Fu u) t.lam)
end Formalism.L2.SG.TermTieOf
