-- Prove2me | solution 1 for GlobalTheory.ArcCM.qat_of_kill_detect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:14:12.509645+00:00
-- url     : https://prove2.me/submissions/e5043731-ac3d-45a4-ad92-9ff6a660778d

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_f5.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecConj
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QbridgeOfNumGood
import Definitions.hex_80.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmFamilyFunctionalsDetectLowCoefficients
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcDatumFamilyFunctionalBoundedLinearOnCuspForStatement
import Definitions.hex_77.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QuotientBoundOfKillDetectConstantRoom
import Theorems.hex_3d.hex_d1.Thm_GlobalTheory_ArcCM_room_of_bounds
import Theorems.hex_b3.hex_04.Thm_P2M_GlobalTheory_ArcCM_log__8ae336c3c260
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_f4.Thm_Formalism_L2_Pj_QAt_beSum_holds
import Theorems.hex_68.hex_bf.Thm_Formalism_L2_Pj_recB_supN_conj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_c2.hex_b1.Thm_GlobalTheory_ArcCM_RunNum_absA_add_le_size
import Theorems.hex_b3.hex_fb.Thm_GlobalTheory_ArcCM_absA_add_le_size
import Theorems.hex_a9.hex_e4.Thm_GlobalTheory_ArcCM_qbridge_of_numGood
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c7.hex_19.Thm_GlobalTheory_T_cmArcDatumFamily_functional_bounded_linear_on_cuspForms
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c2.hex_7c.Thm_P2M_Formalism_L2_Pj_QAt_qat_of_bridge__79649f7d39e3
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
open GlobalTheory GlobalTheory.ArcCM
namespace GlobalTheory.ArcCM
theorem _root_.solution : Known → ∀ (D : D7) (T : Core D) (h : LawsCore T) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ) (large₂ : SizeData₂ D) (Ck Ch Ah C₀ A₀ Cd Ad : ℝ), GlobalTheory.RunIn.GamAt T → InR D j → j < D.R.m → Formalism.MainNotions.Gaps.EtaleWeightGaps.LatAt (recB h) j ka → KillQ h j ka CR Tt cc → DetectQ h j ka CR Tt cc → 1 ≤ zBase large₂ → 0 ≤ C₀ → 0 ≤ Cd → RoomAt large₂ j ka CR Tt cc C₀ A₀ → Real.log (Module.finrank T.Q.c.F ((recB h).Cusp j ka) : ℝ) ≤ WeightFamilies.PPv D large₂ Cd Ad * ka.size → Formalism.MainNotions.Gaps.EtaleWeightGaps.QAt large₂ (recB h) j ka CR Ck Ch Ah (Ch + 3 * C₀ + Cd) (max Ah (max A₀ Ad)) Tt cc := by
  intro hK D T h j ka CR Tt cc large₂ Ck Ch Ah C₀ A₀ Cd Ad hG hj hjm hlat hkill hdet hz hC₀ hCd hroom hdim
  intro hCR hOb hn hlast hsize hT hc hTc
  have hzpos : 0 < zBase large₂ := by linarith
  have hCh : 0 ≤ Ch := by
    have h1 : (1 : ℝ) ≤ WeightFamilies.degO (recB h) := by
      unfold WeightFamilies.degO
      exact_mod_cast Module.finrank_pos
    have h2 : 0 ≤ Ch * zBase large₂ ^ Ah := (Real.log_nonneg h1).trans hOb.1
    exact nonneg_of_mul_nonneg_left h2 (Real.rpow_pos_of_pos hzpos _)
  have hA : (GlobalTheory.ArcCM.absA (T.Q.Dw j) (wtA ka) : ℝ) ≤ ka.size := by
    have h1 := absA_add_le_size T h.pins hj ka
    have h2 : (0 : ℝ) ≤ (fdeg D.host.E : ℝ) * ka.n := by positivity
    linarith
  have hk : (0 : ℝ) ≤ ka.size := (Nat.cast_nonneg _).trans hA
  have hnpos : 0 < nAt D j ka CR Tt cc := Nat.succ_pos _
  obtain ⟨hfin, hsum⟩ := beSum_holds D.host.E (recB h).KO (nAt D j ka CR Tt cc)
    (GlobalTheory.ArcCM.absA (T.Q.Dw j) (wtA ka)) hnpos
  have hP₀ : 0 ≤ C₀ * zBase large₂ ^ A₀ := mul_nonneg hC₀ (Real.rpow_pos_of_pos hzpos _).le
  have hsum' := hsum.trans ((mul_le_mul_of_nonneg_right hroom.2.2 (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hA hP₀))
  have hlog := log₂ (recB h) j ka CR Tt cc hlat
  obtain ⟨hr1, hr2⟩ := room_of_bounds (Ah := Ah) hz hk hCh hC₀ hCd hroom.1 hroom.2.1 (hlog.trans hdim) hsum'
  refine qat_of_bridge' large₂ (recB h) j ka CR Ck Ch Ah _ _ Tt cc hlat
    (qbridge_of_numGood D large₂ (recB h) j ka CR Ch Ah _ _ Tt cc
      (beOf D.host.E (nAt D j ka CR Tt cc) (GlobalTheory.ArcCM.absA (T.Q.Dw j) (wtA ka)))
      (CarchAt D j ka CR Tt cc) (BdegAt large₂ j ka CR Tt cc) hlat (fun la => ?_) hfin hr2
      (recB_supN_conj h j ka) hr1 fun F hF => ?_) hCR hOb hn hlast hsize hT hc hTc
  · unfold beOf
    positivity
  · by_contra hno
    refine hF (hdet F fun K₁ i1 i2 i3 d hd => ?_)
    by_contra hne
    obtain ⟨φ, hφ, hgood⟩ := GlobalTheory.T.cmArcDatumFamily_functional_bounded_linear_on_cuspForms hK D T h j ka CR Tt cc large₂ hG hj hjm K₁ d hd
    refine hno ⟨K₁, i1, i2, i3, φ, fun G hGm => ?_, ?_, hgood⟩
    · exact (hφ G).trans (hkill K₁ d hd G hGm)
    · exact fun h0 => hne ((hφ F).symm.trans h0)
end GlobalTheory.ArcCM
