-- Prove2me | solution 1 for GlobalTheory.RunNum.lamR_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:54.777768+00:00
-- url     : https://prove2.me/submissions/d9aa535b-9dd8-4c67-bc13-42b9c0f3d739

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
import Theorems.hex_44.hex_11.Thm_GlobalTheory_RunNum_dim_le
import Theorems.hex_1f.hex_f9.Thm_GlobalTheory_RunNum_PO_nonneg
import Theorems.hex_12.hex_3d.Thm_GlobalTheory_RunNum_runBaseConstant_two_bounds
import Theorems.hex_43.hex_7f.Thm_GlobalTheory_RunNum_nbR_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e9.hex_2c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Pm_Zpow_le
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
theorem _root_.solution {large₂ : SizeData₂ D} (Q : ParameterChoice' D large₂) {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j) {CL : ℝ}
    (h0 : 0 ≤ CL) (hC : CL ≤ zBase large₂)
    (hg : ∀ i, Real.log (D.host.g i) ≤ 9 * large₂.sc.L + 1) (hn : (w.n : ℝ) ≤ zBase large₂ ^ 5)
    (hs : Real.log w.size ≤ 3 * zBase large₂) : lamR large₂ CL w ≤ 2000000 * zBase large₂ ^ 10 := by
  have hZ := one_le_Z large₂
  have h1 := PO_le large₂
  have h2 := PO_nonneg large₂
  have h3 := dim_le large₂ hj
  have h4 := nbR_le large₂ w hg hn hs
  obtain ⟨h5, h6⟩ := runBaseConstant_two_bounds Q h0 hC
  have hD : (0 : ℝ) < (WeightFamilies.dimY D j : ℝ) + 2 := by positivity
  have hz2 : 1 ≤ zBase large₂ ^ 2 := one_le_pow₀ hZ
  have h7 : Real.log (8 * ((WeightFamilies.dimY D j : ℝ) + 2) ^ 3 * (2 + PO D large₂)) ≤ 236 * zBase large₂ ^ 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have a : Real.log 8 ≤ 8 := Real.log_le_self (by norm_num)
    have b := Real.log_le_self hD.le
    have c : Real.log (2 + PO D large₂) ≤ 2 + PO D large₂ := Real.log_le_self (by linarith)
    push_cast
    linarith
  have a0 : 1 ≤ zBase large₂ ^ 7 := one_le_pow₀ hZ
  have a1 := Zpow_le large₂ (a := 1) (n := 7) (by norm_num)
  have a2 := Zpow_le large₂ (a := 2) (n := 7) (by norm_num)
  have a3 := Zpow_le large₂ (a := 3) (n := 7) (by norm_num)
  have a10 : 1 ≤ zBase large₂ ^ 10 := one_le_pow₀ hZ
  rw [pow_one] at a1
  have eZ : Zb D large₂ = zBase large₂ := rfl
  unfold lamR
  rw [eZ]
  refine max_le (by linarith) ?_
  calc _ ≤ WeightFamilies.PP0v D large₂ CL 2 * (1763 * zBase large₂ ^ 7) := mul_le_mul_of_nonneg_left (by linarith) h5
    _ ≤ 900 * zBase large₂ ^ 3 * (1763 * zBase large₂ ^ 7) := mul_le_mul_of_nonneg_right h6 (by linarith)
    _ = 1586700 * zBase large₂ ^ 10 := by ring
    _ ≤ _ := by linarith
end GlobalTheory.RunNum
