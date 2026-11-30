-- Prove2me | solution 1 for LateralTheory.E.CurveUnitsOrderAtInfinity.LeafUnits_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:10:40.100346+00:00
-- url     : https://prove2.me/submissions/24b8e243-9ec2-4520-a033-23cedb88a371

import Definitions.hex_f8.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfD
import Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
import Definitions.hex_2d.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafFinInfPf
import Definitions.hex_93.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafFinValPf
import Definitions.hex_de.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CurveUnitsOrderAtInfinity
import Theorems.hex_10.hex_c1.Thm_LateralTheory_E_CurveUnitsOrderAtInfinity_minpolyCoeff
import Theorems.hex_11.hex_f4.Thm_LateralTheory_E_CurveUnitsOrderAtInfinity_ordInfHom
import Theorems.hex_aa.hex_09.Thm_LateralTheory_E_E4_LeafNoetherDim_of
import Theorems.hex_84.hex_6f.Thm_LateralTheory_E_E4_LeafOrdAtInfinity_of_cut
import Theorems.hex_ce.hex_06.Thm_LateralTheory_E_E4_LeafUnitsFG_of_dim
import Theorems.hex_78.hex_21.Thm_LateralTheory_E_E4_LeafUnits_of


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
theorem _root_.solution : LateralTheory.E.E4.LeafUnits :=
  LateralTheory.E.E4.LeafUnits_of (LateralTheory.E.E4.LeafUnitsFG_of_dim LateralTheory.E.E4.LeafNoetherDim_of
    (LateralTheory.E.E4.LeafOrdAtInfinity_of_cut ordInfHom minpolyCoeff))
end LateralTheory.E.CurveUnitsOrderAtInfinity
