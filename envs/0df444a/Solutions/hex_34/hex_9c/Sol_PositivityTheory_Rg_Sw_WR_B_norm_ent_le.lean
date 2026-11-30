-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.B.norm_ent_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:52:04.556933+00:00
-- url     : https://prove2.me/submissions/f85d35aa-fc6f-4626-aefb-d4ba924ef5fe

import Definitions.hex_9a.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundB
import Definitions.hex_01.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBound
import Theorems.hex_09.hex_c7.Thm_PositivityTheory_Rg_Sw_WR_B_norm_uM_le
import Theorems.hex_6c.hex_ae.Thm_PositivityTheory_Rg_Sw_WR_B_norm_vM_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.B
open PositivityTheory.Rg.Sw
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.WR.B
theorem _root_.solution {s : ℂ} (hs : s = 1 ∨ s = -1) (y : E n) (e : Bool × Fin n × Fin n) : ‖ent s e y‖ ≤ 1 := by
  unfold ent; split_ifs
  · exact norm_vM_le hs y _ _
  · exact norm_uM_le hs y _ _
end PositivityTheory.Rg.Sw.WR.B
