-- Prove2me | solution 1 for LateralTheory.E.LeafExcRingPf2.leafPb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:46.139302+00:00
-- url     : https://prove2.me/submissions/ab50decd-9556-4804-a7b3-2d469da9fe6a

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf
import Theorems.hex_47.hex_e7.Thm_LateralTheory_E_LeafExcRingPf2_schPb
import Theorems.hex_0e.hex_28.Thm_LateralTheory_E_LeafExcRingPf2_conn_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf2
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf
namespace LateralTheory.E.LeafExcRingPf2
theorem _root_.solution : LeafPb := by
  intro R _ F c X Y g U
  exact (conn_iso R F c (schPb g U).isoPullback _ _ (schPb g U).isoPullback_hom_snd).symm
end LateralTheory.E.LeafExcRingPf2
