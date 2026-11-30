-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothMetric_fsTw_7037ece5c549
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T16:25:33.658935+00:00
-- url     : https://prove2.me/submissions/2442455b-536f-47a9-b841-09d8c181dd91

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsAtlas
import Definitions.hex_0f.hex_2f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineHomogeneousLift
import Definitions.hex_a7.hex_3a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IfaceInh
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_35.hex_df.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeCB
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Theorems.hex_bd.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_contDiff_normSq_coord_8b746f035d67
import Theorems.hex_4a.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_contDiff_qn_7347f66602a3
import Theorems.hex_87.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_qn_pos_4c2a18d18a1b
import Theorems.hex_f8.hex_80.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isOpen_qn_pos_40744ac74b32
import Theorems.hex_da.hex_39.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_logH_fubiniStudyLine_5383bd33f461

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
open MvPolynomial MeasureTheory Topology
open scoped ContDiff
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomog IsMultiHomogIdeal IsRelevant IsMultiProjPrime
  divCycle intNum)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsSNC HoloMap mInt MIntegrable
  logNormSec)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
theorem _root_.solution (P : Ideal (MRing ι1 ℂ)) : IsSmoothMetric P fsTw := by
  intro z hz
  refine ⟨{w | 0 < qn w}, isOpen_qn_pos.mem_nhds (qn_pos hz.1),
    fun w => Real.log (qn w) / 2 - projectiveLineCoordinates 0 w, ?_, fun w hw => ?_⟩
  · exact ((contDiff_qn.contDiffOn.log fun w hw => ne_of_gt hw).div_const 2).sub
      ((contDiff_normSq_coord 0).contDiffOn.div contDiff_qn.contDiffOn fun w hw => ne_of_gt hw)
  · have hp := fubiniStudyLine.pos w hw.2.1
    show Real.log (fubiniStudyLine.h w * Real.exp (-projectiveLineCoordinates 0 w)) = _
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, ← logH, logH_fubiniStudyLine]
    ring
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
