-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointPf.LeafCoordsPoint_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:07:32.216222+00:00
-- url     : https://prove2.me/submissions/90fb14ef-768e-4d7c-9184-d43245ab1d2f

import Definitions.hex_b3.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPfClear
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothOfDefectZero
import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Theorems.hex_b2.hex_45.Thm_LateralTheory_E_LeafCoordsPointPf_LeafCoordsPointLoc_of
import Theorems.hex_ba.hex_ee.Thm_LateralTheory_E_LeafCoordsPointPf_LeafCoordsPoint_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointPf
open LateralTheory.E.LeafCoordsPf
open scoped Pointwise TensorProduct
namespace LateralTheory.E.LeafCoordsPointPf
theorem _root_.solution (hR : LeafCoordsPointRes) : LeafCoordsPoint :=
  LeafCoordsPoint_of (LeafCoordsPointLoc_of hR)
end LateralTheory.E.LeafCoordsPointPf
