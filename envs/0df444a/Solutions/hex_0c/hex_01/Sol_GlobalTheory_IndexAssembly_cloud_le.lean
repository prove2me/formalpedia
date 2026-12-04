-- Prove2me | solution 1 for GlobalTheory.IndexAssembly.cloud_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:50.649282+00:00
-- url     : https://prove2.me/submissions/6c0139e7-0bd6-4168-8ac1-215a943a977f

import Mathlib
import Definitions.hex_97.hex_71.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSmallPrimesLogBoundsOfParams
import Definitions.hex_dd.hex_30.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONPage
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunWeightsSum
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
import Theorems.hex_67.hex_38.Thm_GlobalTheory_IndexAssembly_one_le_b
import Theorems.hex_e9.hex_6b.Thm_GlobalTheory_IndexAssembly_four_le_n
import Theorems.hex_2a.hex_ee.Thm_Formalism_L2_Indef_Tree_OnPage_one_le_b
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
open GlobalTheory GlobalTheory.IndexAssembly
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.L2.Indef.Tree.OnPage GlobalTheory.RunDepth
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
namespace GlobalTheory.IndexAssembly
theorem _root_.solution (Pm : ParameterChoice' D L) : L.sc.X' * (L.Sc + L.etaSz) ≤ L.sc.b := by
  have hx := L.sc.one_lt_alt
  have hX : 0 < L.sc.X' := Real.exp_pos _
  have hn : (4 : ℝ) ≤ D.R.n := by exact_mod_cast four_le_n D
  have hb := one_le_b L
  have hw : L.sc.X' * L.sc.w'' D.R.n = L.sc.b / D.R.n := by
    unfold Scale.w'' Scale.b' Scale.a
    field_simp
  have hw0 : 0 ≤ L.sc.w'' D.R.n := by
    unfold Scale.w'' Scale.b' Scale.a
    positivity
  have hk : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (show 1 ≤ D.R.k by have := D.R.m_add_three_le_k; omega)
  have h1 : L.Sc ≤ L.sc.w'' D.R.n := (le_mul_of_one_le_left L.Sc_pos.le hk).trans Pm.kS_le
  have h2 : L.etaSz ≤ L.sc.w'' D.R.n :=
    (le_mul_of_one_le_left L.etaSz_pos.le L.t_win.1).trans (Pm.teta.trans (div_le_self hw0 hx.le))
  have h3 : L.sc.b / D.R.n ≤ L.sc.b / 4 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hn
  nlinarith
end GlobalTheory.IndexAssembly
