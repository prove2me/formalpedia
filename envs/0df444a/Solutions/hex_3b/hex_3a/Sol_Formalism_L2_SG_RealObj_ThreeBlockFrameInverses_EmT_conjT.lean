-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.EmT_conjT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:12:02.587311+00:00
-- url     : https://prove2.me/submissions/8472aaf0-8ea9-4091-8833-37fc3e640dfa

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
import Theorems.hex_a6.hex_99.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Em_conjT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
variable {r : ℕ}
namespace Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
theorem _root_.solution : ((Em r)ᵀ)ᴴ = Em r := by
  rw [← Em_conjT, Matrix.conjTranspose_conjTranspose]
end Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
