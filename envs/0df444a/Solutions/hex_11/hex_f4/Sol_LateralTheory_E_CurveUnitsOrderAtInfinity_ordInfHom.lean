-- Prove2me | solution 1 for LateralTheory.E.CurveUnitsOrderAtInfinity.ordInfHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:45.342024+00:00
-- url     : https://prove2.me/submissions/13b2b726-3b0c-45a1-b833-b8e9c0dcf4e0

import Definitions.hex_f8.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfD
import Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
import Definitions.hex_2d.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafFinInfPf
import Definitions.hex_93.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafFinValPf
import Definitions.hex_de.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CurveUnitsOrderAtInfinity
import Theorems.hex_22.hex_77.Thm_LateralTheory_E_E4_LeafFinInf_of
import Theorems.hex_0b.hex_7d.Thm_LateralTheory_E_E4_LeafFinVal_of
import Theorems.hex_fd.hex_14.Thm_LateralTheory_E_E4_LeafOrdInfHom_of_local
import Theorems.hex_b4.hex_f0.Thm_P2M_LateralTheory_E_E4_LeafOrdInfLocal_of__ec6328c2aa38


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IntermediateField.algebraAdjoinAdjoin
open LateralTheory LateralTheory.E LateralTheory.E.CurveUnitsOrderAtInfinity
namespace LateralTheory.E.CurveUnitsOrderAtInfinity
theorem _root_.solution : LateralTheory.E.E4.LeafOrdInfHom :=
  LateralTheory.E.E4.LeafOrdInfHom_of_local (LateralTheory.E.E4.LeafOrdInfLocal_of' LateralTheory.E.E4.LeafFinInf_of LateralTheory.E.E4.LeafFinVal_of)
end LateralTheory.E.CurveUnitsOrderAtInfinity
