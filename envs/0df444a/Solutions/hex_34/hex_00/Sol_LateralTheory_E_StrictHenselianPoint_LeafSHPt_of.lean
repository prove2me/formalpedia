-- Prove2me | solution 1 for LateralTheory.E.StrictHenselianPoint.LeafSHPt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:13:54.230533+00:00
-- url     : https://prove2.me/submissions/bfe4f42e-f728-4bbc-8c57-51fb4fae0803

import Definitions.hex_07.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHPtPf
import Definitions.hex_96.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHPtOf
import Theorems.hex_65.hex_9c.Thm_LateralTheory_E_StrictHenselianPoint_leafSHTop
import Theorems.hex_66.hex_d9.Thm_LateralTheory_E_LeafSHPtPf_LeafSHPt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.StrictHenselianPoint
open LateralTheory.E.E4 LateralTheory.E.LeafDegCut LateralTheory.E.LeafSHPtPf
namespace LateralTheory.E.StrictHenselianPoint
theorem _root_.solution (hN : LateralTheory.E.LeafSHPtPf.LeafSHNb) : LateralTheory.E.LeafInj0VPf.LeafSHPt :=
  LateralTheory.E.LeafSHPtPf.LeafSHPt_of hN leafSHTop
end LateralTheory.E.StrictHenselianPoint
