-- Prove2me | solution 2 for GlobalTheory.T.fixedFlag_frameVector_mem_rowLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:31.594479+00:00
-- url     : https://prove2.me/submissions/ac5dfce3-b9a2-4892-98cc-577d1213f5d4

import Mathlib
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFlagFrameVectorMemRowLattice
import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFlagFrameVectorMemRowLatticeStatement
import Theorems.hex_3b.hex_33.Thm_GlobalTheory_Unfold_RowFrame_frame_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D), IsRowLat D F0 Λ → ∀ a, frame (lf D F0) a ∈ Λ := by
  first | exact @GlobalTheory.Unfold.RowFrame.frame_mem | exact GlobalTheory.Unfold.RowFrame.frame_mem | (intros; apply GlobalTheory.Unfold.RowFrame.frame_mem <;> assumption)
end _root_.GlobalTheory.T
