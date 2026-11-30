-- Prove2me | solution 1 for GlobalTheory.T.exists_pos_noShortIntegralVectorFromPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:02:37.829776+00:00
-- url     : https://prove2.me/submissions/8d5a0f16-9f3d-4827-a500-60a3df036342

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPosNoShortIntegralVectorFromPoint
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_85.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPosNoShortIntegralVectorFromPointStatement
import Theorems.hex_08.hex_ae.Thm_GlobalTheory_CuspGeo_firstMin_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (y : I.Ginf), ∃ t : ℝ, 0 < t ∧ NoShort I y t := by
  first | exact @GlobalTheory.CuspGeo.firstMin_pos | exact GlobalTheory.CuspGeo.firstMin_pos | (intros; apply GlobalTheory.CuspGeo.firstMin_pos <;> assumption)
end _root_.GlobalTheory.T
