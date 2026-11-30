-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.stepDuF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:40:19.202785+00:00
-- url     : https://prove2.me/submissions/0658e8a4-96e9-4053-a058-2081f55596b8

import Definitions.hex_29.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_StepLiftG
import Definitions.hex_0d.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_HatZSecondProjTranspose
import Theorems.hex_49.hex_b1.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_ringFirstProj_apply
import Theorems.hex_52.hex_f1.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_ringSecondProj_apply
import Theorems.hex_f8.hex_48.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_uV_add
import Theorems.hex_71.hex_4a.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_uV_mulVec
import Theorems.hex_c9.hex_29.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_stepA_mat
import Theorems.hex_3d.hex_ae.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_dot_adj
import Theorems.hex_2a.hex_57.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_gHat_unit
import Theorems.hex_62.hex_b2.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_llMap_zero_last
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_c9.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_dot_inv_mulVec
import Theorems.hex_73.hex_31.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_dot_inv_vecMul
import Theorems.hex_3e.hex_11.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_gHat_cj
import Theorems.hex_58.hex_3c.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lamV_dot_mem
import Theorems.hex_55.hex_01.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_ph2_cj_eq_ph1
import Theorems.hex_13.hex_c0.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_splitFirstProj_conj
import Theorems.hex_54.hex_ff.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_uV_llMap
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (hL : StepLiftG) : StepDuF := by
  intro F _ _ _ E _ _ _ _ M g hs r T T' TT Zh₁ Zh₂ Z₁ Z₂ Zσ₁ Zσ₂ h₁ h₂ hk γ
  obtain ⟨P, Q, P', γ', hP, hP', hPQ, hPe, hQe, hstar⟩ := hL F E M g hs r T T' TT Zh₁ Zh₂ Z₁ Z₂ Zσ₁ Zσ₂ h₁ h₂ γ
  have hZ₁ := h₁.2.2.2.1
  have hZ₂ := h₂.2.2.2.1
  have hS₁ := h₁.2.2.2.2.1
  have hS₂ := h₂.2.2.2.2.1
  have hTT := h₁.2.2.1
  have hG₁ := gHat_unit hs h₁
  have hG₂ := gHat_unit hs h₂

  have wl : ∀ (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (Z : M.Mat (r + 1)),
      Z.Z.map M.R.subtype = HermSp.ZZplusOf M Zh T T' → IsUnit (gHat g Zh T T').det →
      ∀ m y, dotProduct (uV g (llMap hs Z TT m)) ((gHat g Zh T T')⁻¹.mulVec (uV g y)) ∈ 𝒪[F] := by
    intro Zh Z hZ hG m y
    rw [uV_llMap hs Zh T T' Z TT hZ hTT m, dot_inv_vecMul _ hG]
    exact lamV_dot_mem hs m y
  have wr : ∀ (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (Zσ : M.Mat (r + 1)),
      Zσ.Z.map M.R.subtype = HermSp.ZZplusOf M (Zh.map M.L.cj) T T' → IsUnit (gHat g Zh T T').det →
      ∀ x m, dotProduct (uV g x) ((gHat g Zh T T')⁻¹.mulVec (uV g (llMap hs Zσ TT m))) ∈ 𝒪[F] := by
    intro Zh Zσ hZ hG x m
    rw [uV_llMap hs (Zh.map M.L.cj) T T' Zσ TT hZ hTT m, gHat_cj, Matrix.vecMul_transpose, dot_inv_mulVec _ hG,
      dotProduct_comm]
    exact lamV_dot_mem hs m x
  refine ⟨γ', fun θ₁ θ₂ i₁ i₂ l l₂ w w₂ e1 e2 => ?_⟩
  have t1 : θ₁ (mk1 hs Z₁ TT l) = mk1 hs Z₂ TT (P.mulVec l) := i₁ l _ (hP l)
  have t2 : θ₂ (mk1 hs Zσ₁ TT w) = mk1 hs Zσ₂ TT (P'.mulVec w) := i₂ w _ (hP' w)
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, l₂ = P.mulVec l + llMap hs Z₂ TT m₁ := by
    have : mk1 hs Z₂ TT (P.mulVec l) = mk1 hs Z₂ TT l₂ := t1.symm.trans e1
    obtain ⟨m₁, hm⟩ := (QuotientAddGroup.eq.1 this : -(P.mulVec l) + l₂ ∈ LL hs Z₂ TT)
    exact ⟨m₁, by rw [hm]; abel⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂, w₂ = P'.mulVec w + llMap hs Zσ₂ TT m₂ := by
    have : mk1 hs Zσ₂ TT (P'.mulVec w) = mk1 hs Zσ₂ TT w₂ := t2.symm.trans e2
    obtain ⟨m₂, hm⟩ := (QuotientAddGroup.eq.1 this : -(P'.mulVec w) + w₂ ∈ LL hs Zσ₂ TT)
    exact ⟨m₂, by rw [hm]; abel⟩
  obtain ⟨m, hml, hm⟩ := hstar w

  have hD : (Matrix.fromBlocks (Q.map (rh2 g)) 0 0 (Q.map (rh1 g))).transpose.mulVec (uV g (P'.mulVec w)) =
      uV g (w + llMap hs Zσ₁ TT m) := by
    rw [llMap_zero_last hs Zσ₁ TT m hml]
    funext i
    rcases i with a | a
    · have := congrArg (ph1 g) (hm a)
      simp only [map_sum, map_mul, map_add, splitFirstProj_conj] at this
      simpa [uV, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_transpose, ringSecondProj_apply,
        map_add] using this
    · have := congrArg (ph2 g) (hm a)
      simp only [map_sum, map_mul, map_add, ph2_cj_eq_ph1] at this
      simpa [uV, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_transpose, ringFirstProj_apply,
        map_add] using this
  have hA := stepA_mat hs T T' Zh₁ Zh₂ Z₁ Z₂ hZ₁ hZ₂ P Q hPQ hPe hQe
  have key : dotProduct (uV g (P.mulVec l)) ((gHat g Zh₂ T T')⁻¹.mulVec (uV g (P'.mulVec w))) =
      dotProduct (uV g l) ((gHat g Zh₁ T T')⁻¹.mulVec (uV g w)) +
        dotProduct (uV g l) ((gHat g Zh₁ T T')⁻¹.mulVec (uV g (llMap hs Zσ₁ TT m))) := by
    rw [uV_mulVec P l, dot_adj _ _ _ _ hG₁ hG₂ hA, hD, uV_add, Matrix.mulVec_add, dotProduct_add]
  rw [hm₁, hm₂, uV_add, uV_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, key]
  have a1 := wl Zh₂ Z₂ hZ₂ hG₂ m₁ (P'.mulVec w)
  have a2 := wl Zh₂ Z₂ hZ₂ hG₂ m₁ (llMap hs Zσ₂ TT m₂)
  have a3 := wr Zh₂ Zσ₂ hS₂ hG₂ (P.mulVec l) m₂
  have a4 := wr Zh₁ Zσ₁ hS₁ hG₁ l m
  have : ∀ a b c d e : F, a + b + (c + e) - a = b + c + e := fun a b c d e => by ring
  convert add_mem (add_mem (add_mem a4 a3) a1) a2 using 1
  ring
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
