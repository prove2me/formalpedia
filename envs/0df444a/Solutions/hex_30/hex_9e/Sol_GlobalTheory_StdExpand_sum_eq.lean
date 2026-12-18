-- Prove2me | solution 1 for GlobalTheory.StdExpand.sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:32:40.273485+00:00
-- url     : https://prove2.me/submissions/ac09f28a-29de-413f-9699-918090b79c6d

import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Definitions.hex_a7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralActionUnitCharacterEigen
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealIntegralTensorSwapIffMemIdealSubgroupStatement
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDetCharIndicatorMulIntegralFrameStatement
import Definitions.hex_b0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstMemberIntegralFrameEqStatement
import Definitions.hex_dd.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDetCharIndicatorEqOneOfCongruentOneStatement
import Definitions.hex_72.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitaryLiftIdempotentPartStatement
import Definitions.hex_63.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstConjEqSumCosetIndicators
import Theorems.hex_18.hex_63.Thm_GlobalTheory_StdExpand_int_of_hat
import Theorems.hex_99.hex_33.Thm_GlobalTheory_StdExpand_cong_iff
import Theorems.hex_29.hex_a5.Thm_GlobalTheory_StdExpand_value
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_3a.hex_93.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_id
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_a7.hex_c0.Thm_Formalism_MainNotions_GL3r7_ThetaTheoremsAB_toE
import Theorems.hex_e9.hex_5a.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Herm_had
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_0d.hex_32.Thm_Formalism_MainNotions_TwistedThetaFamilies_TwistedThetaFamily_toE
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_7b.hex_f2.Thm_GlobalTheory_CongApprox_mul_mem_hatId
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_85.hex_91.Thm_GlobalTheory_Core_Rk_TrueE_elim
import Theorems.hex_3a.hex_07.Thm_GlobalTheory_Core_Rk_TrueF_elim
import Theorems.hex_de.hex_ae.Thm_GlobalTheory_FunObj_StdDatum_mul_mem_hatId
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_77.Thm_GlobalTheory_NormSum_mem_intG
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_43.hex_3a.Thm_GlobalTheory_StdRead_CharVal_one_sub_eps_mod
import Theorems.hex_18.hex_a7.Thm_GlobalTheory_T_exists_integral_unitary_lift_idempotentPart
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
noncomputable section
open GlobalTheory GlobalTheory.StdExpand
open GlobalTheory.BotClassDict (finQ)
open GlobalTheory.StdRead.CharVal
variable {D : D7}
local notation "𝔸" => Formalism.MainNotions.StandardLatticesGL3.AE
namespace GlobalTheory.StdExpand
theorem _root_.solution {e : AE D} {𝔪 : Ideal (𝓞 D.host.E)} (hG : GoodMod e 𝔪) {ν : (AE D)ˣ →* Circle} (hK : KillsCong ν 𝔪) {a d : ℕ}
    (had : a ≤ d) {R : Finset (Formalism.MainNotions.StandardLatticesGL3.GA D a)} (hR : ∀ r ∈ R, r ∈ intG D a)
    (hU : ∀ k ∈ intG D a, ∃! r, r ∈ R ∧ CongOne D 𝔪 (r⁻¹ * k)) (W : Matrix (Fin d) (Fin a) (𝔸 D)) :
    ∑ r ∈ R, unitChar ν e (matE r) *
        (if (∀ i j, (topL a W - invM r) i j ∈ hatId D 𝔪) ∧ ∀ i j, a ≤ i.1 → W i j ∈ hatId D 𝔪 then 1 else 0) =
      if (∀ i j, W i j ∈ OhE D) ∧ ∀ i j, a ≤ i.1 → W i j ∈ hatId D 𝔪 then
        starRingEnd ℂ (unitChar ν e ((topL a W).map (toE D))) else 0 := by
  by_cases hc : ((∀ i j, W i j ∈ OhE D) ∧ ∀ i j, a ≤ i.1 → W i j ∈ hatId D 𝔪) ∧ ∃ x, IsUnitDet e ((topL a W).map (toE D)) x
  · obtain ⟨hc, x, hx⟩ := hc
    have hN : ∀ i j, topL a W i j ∈ OhE D := fun i j => by
      rw [topL, dif_pos ⟨i.2.trans_le had, j.2⟩]
      exact hc.1 _ _
    obtain ⟨S, -, he, -⟩ := id hG
    obtain ⟨k, hk, hkN⟩ := GlobalTheory.T.exists_integral_unitary_lift_idempotentPart e S he _ hN x hx
    have h1 : ∀ i j, (topL a W - invM k) i j ∈ hatId D 𝔪 := fun i j => by
      have := GlobalTheory.FunObj.StdDatum.mul_mem_hatId (sub_mem (hN i j) ((GlobalTheory.NormSum.mem_intG k).1 hk i j).2) (one_sub_eps_mod hG)
      convert this using 1
      rw [Matrix.sub_apply, invM]
      linear_combination -hkN i j
    obtain ⟨r, ⟨hr, hrk⟩, hu⟩ := hU k hk
    have h2 := (cong_iff hk h1).2 hrk
    rw [if_pos hc, Finset.sum_eq_single r (fun s hs hsr => ?_) (fun h => (h hr).elim), if_pos ⟨h2, hc.2⟩, mul_one,
      (value hG hK (hR r hr) h2).2]
    rw [if_neg fun h => hsr (hu s ⟨hs, (cong_iff hk h1).1 h.1⟩), mul_zero]
  · rw [Finset.sum_eq_zero fun r hr => ?_]
    · split_ifs with h
      · rw [unitChar, dif_neg fun hx => hc ⟨h, hx⟩, map_zero]
      · rfl
    · rw [if_neg fun h => hc ⟨⟨fun i j => ?_, h.2⟩, (value hG hK (hR r hr) h.1).1⟩, mul_zero]
      by_cases hi : i.1 < a
      · have := add_mem (int_of_hat (h.1 ⟨i.1, hi⟩ j)) ((GlobalTheory.NormSum.mem_intG r).1 (hR r hr) ⟨i.1, hi⟩ j).2
        rwa [Matrix.sub_apply, invM, sub_add_cancel, topL, dif_pos ⟨i.2, j.2⟩] at this
      · exact int_of_hat (h.2 i j (not_lt.1 hi))
end GlobalTheory.StdExpand
