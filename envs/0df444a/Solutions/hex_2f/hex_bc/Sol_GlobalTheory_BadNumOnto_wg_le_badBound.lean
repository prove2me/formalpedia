-- Prove2me | solution 1 for GlobalTheory.BadNumOnto.wg_le_badBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:18:41.268619+00:00
-- url     : https://prove2.me/submissions/eb1c4596-d444-4d5c-8a70-2deea379b984

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_28.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamPSizesRecord
import Definitions.hex_7c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDivSqrtLeFourExp
import Definitions.hex_f0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadShareSizeBoundsAlongFamily
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_dd.hex_60.Thm_Formalism_IndefR_Seed_FrmC_neg_div
import Theorems.hex_b4.hex_84.Thm_Formalism_L2_SG_Pf_Tau_t4
import Theorems.hex_09.hex_0d.Thm_Formalism_L2_SG_Pf_Tau_t5
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.ShareOn Formalism.MainNotions.ArithmeticCylinders
open GlobalTheory GlobalTheory.BadNumOnto
open GlobalTheory.BadShare
namespace GlobalTheory.BadNumOnto
theorem _root_.solution (g m N q : ℝ) (n : ℕ) (r : ℝ) (hg : 2 ≤ g) (hm : 0 ≤ m) (hr : 100 ≤ r) (hrN : r ≤ N) :
    3 * (n : ℝ) / g + 23 * (n : ℝ) * Real.log g / Real.sqrt g +
        2 * (n : ℝ) * m * (1 / (4 * q) + (1 + Real.log r) / (g - 1)) + r / 2 * (7 / 8 : ℝ) ^ n +
        Real.exp (-(n : ℝ) / (5 * Real.log r)) ≤ badBound g n m N q := by
  unfold badBound
  have hf : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 < r := by linarith
  have hlr : 0 < Real.log r := Real.log_pos (by linarith)
  have hlN : Real.log r ≤ Real.log N := Real.log_le_log hr0 hrN
  have hg1 : 0 < g - 1 := by linarith
  have t3 : 2 * (n : ℝ) * m * (1 / (4 * q) + (1 + Real.log r) / (g - 1)) ≤
      2 * (n : ℝ) * m * (1 / (4 * q) + (1 + Real.log N) / (g - 1)) := by
    have : (1 + Real.log r) / (g - 1) ≤ (1 + Real.log N) / (g - 1) :=
      div_le_div_of_nonneg_right (by linarith) hg1.le
    have h0 : 0 ≤ 2 * (n : ℝ) * m := by positivity
    nlinarith
  have t4 : r / 2 * (7 / 8 : ℝ) ^ n ≤ N / 2 * (7 / 8 : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    have : 0 ≤ (7 / 8 : ℝ) ^ n := by positivity
    nlinarith
  have t5 : Real.exp (-(n : ℝ) / (5 * Real.log r)) ≤ Real.exp (-((n : ℝ) / (10 * Real.log N))) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hf (by positivity) (by linarith)
  linarith
end GlobalTheory.BadNumOnto
