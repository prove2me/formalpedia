-- Prove2me | solution 1 for GlobalTheory.RunNum.log_size_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:52:46.488761+00:00
-- url     : https://prove2.me/submissions/d31192fa-3091-4788-8155-7a8a68f200bf

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_38.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageBoundPolynomialDomination
import Theorems.hex_b9.hex_8f.Thm_GlobalTheory_RunNum_one_le_size
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_9d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Pm_log_b
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.RunNum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm Formalism.BasicNotions.LevelStarExponents
variable {D : D7}
namespace GlobalTheory.RunNum
theorem _root_.solution (large₂ : SizeData₂ D) {j : ℕ} (w : WeightFamilies.Wt D j) {CK : ℝ} (hC : CK ≤ zBase large₂)
    (h : w.size ≤ CK * D.R.k * D.R.f * large₂.sc.b) : Real.log w.size ≤ 3 * zBase large₂ := by
  have hZ := one_le_Z large₂
  have hb : 0 < large₂.sc.b := Real.exp_pos _
  have hkf : (D.R.k : ℝ) * D.R.f ≤ zBase large₂ := by
    have h1 := fr_le_Z large₂
    have h2 := k_le_r D
    have h3 := two_le_f D
    nlinarith
  have h0 : (0 : ℝ) ≤ (D.R.k : ℝ) * D.R.f := by positivity
  have h2 : CK * D.R.k * D.R.f ≤ zBase large₂ * zBase large₂ := by
    rw [mul_assoc]
    exact mul_le_mul hC hkf h0 (by linarith)
  have h3 : w.size ≤ zBase large₂ * zBase large₂ * large₂.sc.b := h.trans (mul_le_mul_of_nonneg_right h2 hb.le)
  have h4 := Real.log_le_log (by linarith [one_le_size w]) h3
  have hZ0 : 0 < zBase large₂ := by linarith
  rw [Real.log_mul (by positivity) hb.ne', Real.log_mul hZ0.ne' hZ0.ne', log_b] at h4
  have h5 := Real.log_le_self hZ0.le
  have h6 := L_le_Z large₂
  linarith
end GlobalTheory.RunNum
