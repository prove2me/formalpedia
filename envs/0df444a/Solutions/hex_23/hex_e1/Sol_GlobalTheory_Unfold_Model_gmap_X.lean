-- Prove2me | solution 1 for GlobalTheory.Unfold.Model.gmap_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:42:01.894921+00:00
-- url     : https://prove2.me/submissions/aa42efdc-e186-4db3-88d9-c543100693f2

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Theorems.hex_02.hex_92.Thm_GlobalTheory_Unfold_Model_mem_gmap
import Theorems.hex_9a.hex_d9.Thm_GlobalTheory_Unfold_Model_mem_X_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
namespace GlobalTheory.Unfold.Model
theorem _root_.solution {T : D.host.E} (F : LFlag (VS D) D.R.rS T) {h : GV D} (hf : ∀ a, h (frame F a) = frame F a) :
    Formalism.HermitianLatticesTheory.gmap h (toO (VS D) (Xsp F)) = toO (VS D) (Xsp F) := by
  ext x; rw [mem_gmap]
  have := mem_X_iff F hf (h.symm x)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this.symm
end GlobalTheory.Unfold.Model
