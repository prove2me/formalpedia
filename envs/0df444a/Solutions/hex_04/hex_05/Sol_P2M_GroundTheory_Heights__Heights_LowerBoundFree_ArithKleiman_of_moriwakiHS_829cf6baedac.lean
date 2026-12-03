-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_ArithKleiman_of_moriwakiHS_829cf6baedac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:58:09.969606+00:00
-- url     : https://prove2.me/submissions/26e0a3a5-c8d1-4c8c-b90a-dc9136bf51b2

import Mathlib
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_80.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PtsIntegralCurveConst
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_be.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_OfMoriwakiHS
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_27.hex_91.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_proof_1a53106a6849
import Theorems.hex_ba.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_proof_778fdb38237b
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace ArithKleiman
theorem _root_.solution (hM : MoriwakiHSStatement) (hB : BirationalModelExists.Statement) :
    ArithKleiman.Statement := by
  intro K _ ι _ P P0 D A II hII hP hP0 hsemi hnef hconj hW
  obtain ⟨Ω, _, y, hyP, hbir⟩ := hB K ι P (D + 1) hP
  subst hyP
  have hgen : NefOnGeneric (mCoordIdeal y) A :=
    NefOnGenericOfSemipos.proof K ι (mCoordIdeal y) P0 A hP0 hsemi
  have hlim := hM K ι Ω y D A P0 II hII hP hbir hP0 hsemi hconj hnef hgen hW
  refine ge_of_tendsto' hlim fun n => div_nonneg ?_ ?_
  · exact Real.log_natCast_nonneg _
  · positivity
end ArithKleiman
end GroundTheory.Heights₂.Heights.LowerBoundFree
