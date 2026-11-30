-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPf.NakH.LeafCoords_of_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:01:35.174805+00:00
-- url     : https://prove2.me/submissions/a851d922-8432-4fbc-ba70-e42984e74a70

import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
import Definitions.hex_ee.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPfNakH
import Theorems.hex_f6.hex_e5.Thm_LateralTheory_E_LeafCoordsPf_NakH_nakH
import Theorems.hex_6e.hex_5d.Thm_LateralTheory_E_LeafCoordsPf_LeafCoords_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPf.NakH
open scoped Pointwise
open Polynomial
namespace LateralTheory.E.LeafCoordsPf.NakH
theorem _root_.solution (hPt : LeafCoordsPoint) : LateralTheory.E.LeafChartRingPf.LeafCoords :=
  LeafCoords_of hPt nakH
end LateralTheory.E.LeafCoordsPf.NakH
