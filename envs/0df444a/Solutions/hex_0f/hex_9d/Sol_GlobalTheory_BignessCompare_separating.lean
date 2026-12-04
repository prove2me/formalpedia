-- Prove2me | solution 1 for GlobalTheory.BignessCompare.separating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:46:09.475971+00:00
-- url     : https://prove2.me/submissions/488db4c8-780d-434f-be48-9643c54554bb

import Mathlib
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Definitions.hex_92.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FullTranscendenceDegree
import Definitions.hex_70.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitAndGenValInj
import Definitions.hex_fb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NoCommonZeroOfReadings
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_b1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosLowerBoundSections
import Theorems.hex_1c.hex_a4.Thm_GlobalTheory_BignessCompare_formsEv_inc
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_c7.Thm_Formalism_L2_Pj_ptNorm_nonneg
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e7.hex_7a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FullTranscendenceDegree_ptNorm_nonneg
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_5d.hex_9d.Thm_GlobalTheory_Reg_compSplit_and_genValInj
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BignessCompare
open Formalism.L2.Pj NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.IndefiniteRowSideFullHecke.FullTranscendenceDegree (CuspAt XP Generates ptNorm l2Norm FullTrdeg SmallForm ExistsNonzeroCuspFormOfWeightPair CurveModelAt CurveModelExists
  ptNorm_nonneg)
variable {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
  {ka wL wF : WeightFamilies.Wt D j}
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.BignessCompare
theorem _root_.solution (H : HasForms h j hG wL) (Z : Comp (T.Q.Xo j) T.Q.c) :
    ∃ g : CuspAt h j wL, formsEvR j hG (genFromTest h j hj hG) Z ((XP h j hj).inc wL g) ≠ 0 ∧
      ∀ Z', Z' ≠ Z → formsEvR j hG (genFromTest h j hj hG) Z' ((XP h j hj).inc wL g) = 0 := by
  obtain ⟨g, hg⟩ := H Z
  obtain ⟨g', e1, e2⟩ := (GlobalTheory.Reg.compSplit_and_genValInj D T h j hj hG).1 Z wL g
  exact ⟨g', fun h0 => hg (e1.symm.trans ((formsEv_inc h j hj hG Z wL g').symm.trans h0)),
    fun Z' hZ => (formsEv_inc h j hj hG Z' wL g').trans (e2 Z' hZ)⟩
end GlobalTheory.BignessCompare
