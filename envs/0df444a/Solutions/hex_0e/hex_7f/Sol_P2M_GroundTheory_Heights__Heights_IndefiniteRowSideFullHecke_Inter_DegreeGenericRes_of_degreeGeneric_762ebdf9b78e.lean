-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreeGenericRes_of_degreeGeneric_762ebdf9b78e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:40:00.55452+00:00
-- url     : https://prove2.me/submissions/e39600d5-c4c8-420a-b336-e9796d49303a

import Mathlib
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_36.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsArithVarNoBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace DegreeGenericRes
theorem _root_.solution (h : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement) :
    DegreeGenericRes.Statement :=
  fun K _ _ ι _ P e L hP hL _ => h K ι P e L hP hL
end DegreeGenericRes
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
