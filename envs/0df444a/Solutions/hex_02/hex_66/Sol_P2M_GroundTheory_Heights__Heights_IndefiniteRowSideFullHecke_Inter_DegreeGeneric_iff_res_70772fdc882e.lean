-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreeGeneric_iff_res_70772fdc882e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:58:59.36283+00:00
-- url     : https://prove2.me/submissions/4ef47998-3f16-4222-bd32-0dc6730bfc20

import Mathlib
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_36.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsArithVarNoBlocks
import Theorems.hex_0e.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreeGenericRes_of_degreeGeneric_762ebdf9b78e
import Theorems.hex_5f.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isProjVarQ_of_isArithVar_5640a3c8ef08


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
namespace DegreeGeneric
theorem _root_.solution (hR : ResComps.Statement) :
    GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement ↔ DegreeGenericRes.Statement :=
  ⟨DegreeGenericRes.of_degreeGeneric, fun h K _ _ ι _ P e L hP hL =>
    h K ι P e L hP hL (hR K ι _ e (isProjVarQ_of_isArithVar hP))⟩
end DegreeGeneric
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
