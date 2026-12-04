-- Prove2me | solution 1 for GlobalTheory.FinalJoin.RecordRun.wF_size_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:25:32.681483+00:00
-- url     : https://prove2.me/submissions/177f02b9-d221-4b5b-99cf-5229e03546c8

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Theorems.hex_15.hex_97.Thm_GlobalTheory_FinalJoin_RecordRun_DF_wF_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8c.hex_3c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_nW_le
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of
import Theorems.hex_5d.hex_33.Thm_GlobalTheory_RunJoin_InhAll_mu_le_r
import Theorems.hex_16.hex_74.Thm_GlobalTheory_RunJoin_InhAll_one_le_mu
import Theorems.hex_5a.hex_4b.Thm_GlobalTheory_RunJoin_InhAll_size_eq
import Theorems.hex_7b.hex_d0.Thm_GlobalTheory_RunNuTest_dim_eq
import Theorems.hex_4c.hex_7a.Thm_GlobalTheory_RunNuTest_weights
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
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.RecordRun
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh GlobalTheory.RunJoin.InhAll GlobalTheory.FinalJoin
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} {j : ℕ}
variable (T : ParamsT D L P) (hK : DV.KapDef D) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L) (hx : 3 ≤ L.sc.x)
  (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include h1 h2
include S hZ
namespace GlobalTheory.FinalJoin.RecordRun
theorem _root_.solution : (fR T hK j).size ≤
    ((WeightFamilies.dimY D j : ℝ) + 2) * (lR T hK j).size + 5 * D.R.f * (D.R.r : ℝ) ^ 2 * T.TO := by
  have hR := rn_of T S hZ
  obtain ⟨-, -, hL, hF, -⟩ := GlobalTheory.RunNuTest.weights T hK h1 h2
  have hd := GlobalTheory.RunNuTest.dim_eq T h1 h2
  have a0 := DF_wF_le h1 h2 hL hF (by rw [hd]; exact T.TO_nW) (by rw [hd]; have := T.TO_40; omega)
  have a1 : (WeightAlgebra.DF (fR T hK j) : ℝ) ≤ ((WeightFamilies.dimY D j : ℝ) + 2) * WeightAlgebra.DF (lR T hK j) + D.R.f * ((D.R.r : ℝ) ^ 2 * (3 * T.TO)) := by
    exact_mod_cast a0
  have hm := one_le_mu (D := D) (j := j)
  have hm2 := mu_le_r (D := D) (j := j)
  have hn : (T.nP : ℝ) ≤ T.TO := hR.nPW.trans hR.nW_le
  have a2 : (D.R.f : ℝ) * mu D j * D.R.r * T.nP ≤ (D.R.f : ℝ) * D.R.r * D.R.r * T.TO := by gcongr
  have a3 : (0 : ℝ) ≤ ((WeightFamilies.dimY D j : ℝ) + 2) * (D.R.f * mu D j * D.R.r * T.nWn) := by positivity
  have a4 : (0 : ℝ) ≤ WeightFamilies.dimY D j := Nat.cast_nonneg _
  have a5 : (0 : ℝ) ≤ (D.R.f : ℝ) * D.R.r * D.R.r * T.TO := by positivity
  rw [size_eq, size_eq, show (fR T hK j).n = T.nP from rfl, show (lR T hK j).n = T.nWn from rfl]
  linarith
end GlobalTheory.FinalJoin.RecordRun
