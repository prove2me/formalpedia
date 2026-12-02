-- Prove2me | solution 1 for LateralTheory.EtaleTrace.TwZero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:26.358771+00:00
-- url     : https://prove2.me/submissions/1e211630-96ff-47f5-a353-670157b37cbe

import Definitions.hex_81.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfGlue
import Definitions.hex_ae.hex_da.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPf
import Theorems.hex_e7.hex_84.Thm_LateralTheory_EtaleTrace_primLoc_of
import Theorems.hex_38.hex_d8.Thm_LateralTheory_EtaleTrace_TwZero_of_primLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace
theorem _root_.solution (hTw : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc) (hS : PrimSplit) (hL : SplitLoc) : TwZero :=
  TwZero_of_primLoc hTw (primLoc_of hS hL)
end LateralTheory.EtaleTrace
