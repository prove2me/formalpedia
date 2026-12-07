-- Prove2me | solution 1 for GlobalTheory.KerT.JetsInhab.exists_pre_sized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:34.198253+00:00
-- url     : https://prove2.me/submissions/28e18b8c-d7b3-4b84-bd23-8cc0e6f5a8f6

import Mathlib
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JetsAllOfColIn
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColInJetsIn
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardDvdCardGL
import Definitions.hex_93.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHFrameDtPackPre
import Definitions.hex_25.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHypJetsAll
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_88.hex_9d.Thm_GlobalTheory_Mem_ColsModel_T_win
import Theorems.hex_5c.hex_b5.Thm_GlobalTheory_Mem_DuInt_duStarOf_nat
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_b5.hex_39.Thm_GlobalTheory_Mem_exists_pre_two_words
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory GlobalTheory.KerT
open GlobalTheory.KerT.JetsInhab
open GlobalTheory.Mem GlobalTheory.Mem.Col2
namespace GlobalTheory.KerT.JetsInhab
theorem _root_.solution : ∃ P : Pre, StagesInhab.HasLetters P ∧ Nonempty (PreX P) ∧
    (letI := P.host.cmStar; DiagSpaces P.sp) ∧ ∀ u, (P.duStar u : ℝ) = duStarOf P.host (P.hcW u) := by
  obtain ⟨P, ⟨X⟩, -, -, ⟨hD, -⟩, Del, letter, h1, -, h3, h4⟩ := exists_pre_two_words
  obtain ⟨du, hdu, e⟩ := DuInt.duStarOf_nat _ P.host (P.hcW P.u₀) P.g_cond X.g_big
  have hT : (0 : ℝ) < P.T P.u₀ := Nat.cast_pos.2 (P.T_prime _).pos
  have hd : (0 : ℝ) < du := Nat.cast_pos.2 hdu
  have hG : 0 < P.GamP := zero_lt_one.trans P.one_lt_gammaP
  have hf : (0 : ℝ) < P.R.f := by
    have : 0 < P.R.f := by unfold Ranks.f Ranks.n; positivity
    exact_mod_cast this
  have hk : (0 : ℝ) < P.R.k := by
    have := P.R.m_add_three_le_k
    exact_mod_cast (by omega : 0 < P.R.k)
  have hfk : (0 : ℝ) < (P.R.f : ℝ) * P.R.k := mul_pos hf hk
  have key : ((P.T P.u₀ : ℝ) ^ ((P.R.f : ℝ) * P.R.k) * P.GamP ^ (2 : ℝ) * du / du) ^ ((1 : ℝ) / (P.R.f * P.R.k)) *
      P.GamP ^ (-(2 : ℝ) / (P.R.f * P.R.k)) = P.T P.u₀ := by
    rw [mul_div_cancel_right₀ _ hd.ne', Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hT.le,
      ← Real.rpow_mul hG.le, mul_assoc, ← Real.rpow_add hG, mul_one_div_cancel hfk.ne', Real.rpow_one,
      show (2 : ℝ) * (1 / (P.R.f * P.R.k)) + -2 / (P.R.f * P.R.k) = 0 by ring, Real.rpow_zero, mul_one]
  let Q : Pre := { P with
    Word := Unit
    wordFin := inferInstance
    u₀ := ()
    hcW := fun _ => P.hcW P.u₀
    hcW_base := P.hcW_base
    hcW_v := fun _ => P.hcW_v _
    hcW_b := fun _ => P.hcW_b _
    hcW_e := fun _ => P.hcW_e _
    hcW_first := fun _ => P.hcW_first _
    hcW_last := fun _ => P.hcW_last _
    T := fun _ => P.T P.u₀
    T_level := fun _ => P.T_level _
    T_norm := fun _ => P.T_norm _
    sp_T := P.sp_T
    cOf := fun _ => P.cOf P.u₀
    cOf_ne := fun _ => P.cOf_ne _
    cOf_eq := fun _ => P.cOf_eq _
    T_ne_pde := fun _ => P.T_ne_pde _
    duStar := fun _ => du
    duStar_pos := fun _ => hdu
    Dstar := (P.T P.u₀ : ℝ) ^ ((P.R.f : ℝ) * P.R.k) * P.GamP ^ (2 : ℝ) * du
    Dstar_pos := by positivity
    T_win := fun _ => by
      rw [key]
      exact ⟨le_rfl, le_mul_of_one_le_left hT.le (le_add_of_nonneg_right (by positivity))⟩ }
  refine ⟨Q, ⟨Del, fun _ => letter P.u₀, h1, fun _ _ _ => rfl, fun _ => h3 _, fun _ => h4 _⟩, ⟨{ X with
    piT := fun _ => X.piT P.u₀
    piT_K := fun _ => X.piT_K _
    piT_norm := fun _ => X.piT_norm _
    piT_cong := fun _ => X.piT_cong _
    hcW_inj := fun _ _ _ => rfl
    T_gt := fun _ => X.T_gt _
    spread_le := fun _ => X.spread_le _ }⟩, hD, fun _ => e⟩
end GlobalTheory.KerT.JetsInhab
