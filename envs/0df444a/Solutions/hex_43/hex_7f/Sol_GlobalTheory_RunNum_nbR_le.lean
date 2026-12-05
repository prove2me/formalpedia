-- Prove2me | solution 1 for GlobalTheory.RunNum.nbR_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:50:20.456544+00:00
-- url     : https://prove2.me/submissions/d4409a8f-3d3e-4bc6-a38b-1827ec1d1947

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
import Theorems.hex_de.hex_6f.Thm_GlobalTheory_RunNum_one_add_DF_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e9.hex_2c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Pm_Zpow_le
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
theorem _root_.solution (large₂ : SizeData₂ D) {j : ℕ} (w : WeightFamilies.Wt D j)
    (hg : ∀ i, Real.log (D.host.g i) ≤ 9 * large₂.sc.L + 1) (hn : (w.n : ℝ) ≤ zBase large₂ ^ 5)
    (hs : Real.log w.size ≤ 3 * zBase large₂) : nbR large₂ w ≤ 241 * zBase large₂ ^ 7 := by
  have hZ := one_le_Z large₂
  have hL := L_le_Z large₂
  have h1 := PO_le large₂
  have h2 := log_g_sum (L := large₂) hg
  have h3 : Real.log (1 + (WeightAlgebra.DF w : ℝ)) ≤ 3 * zBase large₂ :=
    (Real.log_le_log (by positivity) (one_add_DF_le w)).trans hs
  have h4 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h5 : (D.R.f : ℝ) * D.R.r * w.n ≤ zBase large₂ * zBase large₂ ^ 5 :=
    mul_le_mul (fr_le_Z large₂) hn (by positivity) (by linarith)
  have h6 : (D.R.f : ℝ) * D.R.r * w.n * (Real.log ((D.host.g 0 : ℝ) * D.host.g 1) + Real.log (1 + (WeightAlgebra.DF w : ℝ))) ≤
      23 * zBase large₂ ^ 7 := by
    calc _ ≤ (D.R.f : ℝ) * D.R.r * w.n * (23 * zBase large₂) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ zBase large₂ * zBase large₂ ^ 5 * (23 * zBase large₂) := mul_le_mul_of_nonneg_right h5 (by linarith)
      _ = _ := by ring
  have a := Zpow_le large₂ (a := 0) (n := 7) (by norm_num)
  have b := Zpow_le large₂ (a := 2) (n := 7) (by norm_num)
  rw [pow_zero] at a
  unfold nbR
  push_cast
  linarith
end GlobalTheory.RunNum
