-- Prove2me | solution 1 for GlobalTheory.Unfold.Model.Lrep_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:44.664772+00:00
-- url     : https://prove2.me/submissions/c897bed1-4a24-49e5-8c06-0e05e00da69a

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Theorems.hex_fb.hex_3c.Thm_GlobalTheory_Unfold_Model_gmap_inf
import Theorems.hex_c2.hex_d7.Thm_GlobalTheory_Unfold_Model_gmap_orth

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
theorem _root_.solution {T : D.host.E} (F : LFlag (VS D) D.R.rS T) {h : GV D} (hi : h ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hf : ∀ a, h (frame F a) = frame F a) (Λ : LV D) : Lrep (Formalism.HermitianLatticesTheory.gmap h Λ) F = Formalism.HermitianLatticesTheory.gmap h (Lrep Λ F) := by
  rw [Lrep, Lrep, gmap_inf, gmap_orth F hi hf]
end GlobalTheory.Unfold.Model
