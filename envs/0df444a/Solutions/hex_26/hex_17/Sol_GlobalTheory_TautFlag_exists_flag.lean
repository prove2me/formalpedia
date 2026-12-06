-- Prove2me | solution 1 for GlobalTheory.TautFlag.exists_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:43:37.834489+00:00
-- url     : https://prove2.me/submissions/ef2154ed-1435-46a2-9060-ae316d6f73ea

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Definitions.hex_d2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstIsometricDualO1Statement
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1Statement
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValueStatement
import Definitions.hex_fc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
import Theorems.hex_08.hex_48.Thm_GlobalTheory_TautFlag_selfInter
import Theorems.hex_9c.hex_8f.Thm_GlobalTheory_TautFlag_flagBc_flag
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_ArInt_Model_IsConst_isSelfInter
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_cb.hex_f5.Thm_GlobalTheory_FlagZ_IsHh_isSelfInter
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_f9.hex_77.Thm_GlobalTheory_HermLB_Isometric_isSelfInter
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c9.hex_72.Thm_GlobalTheory_T_graded_first_isometric_dual_O1
import Theorems.hex_b9.hex_86.Thm_GlobalTheory_T_graded_second_isometric_O1
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.ProjSpace GlobalTheory.HermFrame GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TautFlag
namespace GlobalTheory.TautFlag
theorem _root_.solution : GlobalTheory.Published.ArCalc → haveI := ProjSpace.isRegSurf_line.isIntegral;
    ∃ fl : Vert.Flag (HermVB.std (PSpace.str ℤ 1) 2).E 2,
      (VMetric.grLB fl 0 (HermVB.std (PSpace.str ℤ 1) 2).cInf).Isometric (ProjSpace.hermitianTwistingSheaf ℤ 1).dual ∧
        (HermVB.std (PSpace.str ℤ 1) 2).h.flagBc fl = 1 ∧
          VMetric.IsFlagCh2 (HermVB.std (PSpace.str ℤ 1) 2).cInf fl 0 := fun HC => by
  have := ProjSpace.isRegSurf_line.isIntegral
  obtain ⟨s₁, s₂⟩ := selfInter HC
  have hX := ProjSpace.isArithVar_int 1
  refine ⟨flag, GlobalTheory.T.graded_first_isometric_dual_O1, flagBc_flag.2, flagBc_flag.1, ![1 / 2, 1 / 2], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact GlobalTheory.T.graded_first_isometric_dual_O1.symm.isSelfInter hX s₂
    · exact GlobalTheory.T.graded_second_isometric_O1.symm.isSelfInter hX s₁
  · rw [flagBc_flag.2, Fin.sum_univ_two]
    norm_num
end GlobalTheory.TautFlag
