-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstIso_forward_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:07:19.031133+00:00
-- url     : https://prove2.me/submissions/842cb2ee-97f1-4a8a-901c-dde05b0dee8e

import Definitions.hex_b9.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstIsoLinear
import Definitions.hex_6c.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_SelfDualLatticesOneOrbit
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_95.hex_c9.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstIso_linear
import Theorems.hex_4c.hex_da.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstQuotient_eq_zero_iff
import Theorems.hex_e5.hex_d6.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_headCols_le_LL
import Theorems.hex_79.hex_8c.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_kap_common
import Theorems.hex_02.hex_d9.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_ker_fact
import Theorems.hex_4d.hex_83.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_laG_b
import Theorems.hex_2c.hex_3a.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_laG_e
import Theorems.hex_e1.hex_f0.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_match1_symm
import Theorems.hex_c0.hex_80.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_mk_eq_of
import Theorems.hex_3d.hex_4a.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_olin_symm
import Theorems.hex_85.hex_9c.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_trO_one
import Theorems.hex_d5.hex_6b.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_unit_zzm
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
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution : FirstIsometryForward := by
  intro F _ _ _ E _ _ _ _ M g hs r T T' TT Zh₁ Zh₂ Z₁ Z₂ Zσ₁ Zσ₂ H₁ H₂ hK θ hO hM
  obtain ⟨-, -, hTT, hZ₁, -, hu₁, hG₁⟩ := H₁
  obtain ⟨-, -, -, hZ₂, -, hu₂, hG₂⟩ := H₂
  obtain ⟨γ₀, h₀⟩ := firstIso_linear hs T T' TT hTT Zh₁ Zh₂ Z₁ Z₂ hZ₁ hZ₂ hu₁ hu₂ hG₂ θ hO hM
  obtain ⟨γ₁, h₁⟩ := firstIso_linear hs T T' TT hTT Zh₂ Zh₁ Z₂ Z₁ hZ₂ hZ₁ hu₂ hu₁ hG₁ θ.symm (olin_symm hs θ hO)
    (match1_symm hs θ hM)
  have c10 : γ₁ ∘ₗ γ₀ = LinearMap.id := by
    apply LinearMap.ext
    intro m
    obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (γ₀ (Submodule.Quotient.mk l))
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (γ₁ (Submodule.Quotient.mk x))
    obtain ⟨e1, e2⟩ := h₀ l x hx.symm
    obtain ⟨e3, e4⟩ := h₁ x y hy.symm
    rw [LinearMap.comp_apply, ← hx, ← hy, LinearMap.id_apply]
    refine mk_eq_of hs T T' TT hTT Zh₁ Z₁ hZ₁ hu₁ hG₁ ?_ (e4.trans e2)
    rw [← e3, ← e1, AddEquiv.symm_apply_apply]
  have c01 : γ₀ ∘ₗ γ₁ = LinearMap.id := by
    apply LinearMap.ext
    intro m
    obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (γ₁ (Submodule.Quotient.mk l))
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (γ₀ (Submodule.Quotient.mk x))
    obtain ⟨e1, e2⟩ := h₁ l x hx.symm
    obtain ⟨e3, e4⟩ := h₀ x y hy.symm
    rw [LinearMap.comp_apply, ← hx, ← hy, LinearMap.id_apply]
    refine mk_eq_of hs T T' TT hTT Zh₂ Z₂ hZ₂ hu₂ hG₂ ?_ (e4.trans e2)
    rw [← e3, ← e1, AddEquiv.apply_symm_apply]
  let γ : MbMod Z₁.Z ≃ₗ[M.R] MbMod Z₂.Z :=
    { γ₀ with
      invFun := γ₁
      left_inv := fun x => by simpa using LinearMap.congr_fun c10 x
      right_inv := fun x => by simpa using LinearMap.congr_fun c01 x }
  have hkap := kap_common hs T T' Zh₁ Zh₂ hu₁ hu₂ hK
  have hb : γ (bCls Z₁.Z) = bCls Z₂.Z := by
    show γ₀ (bCls Z₁.Z) = bCls Z₂.Z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (γ₀ (bCls Z₁.Z))
    rw [← hx]
    rw [bCls, col_eq_mulVec] at hx
    obtain ⟨e1, e2⟩ := h₀ _ x hx.symm
    rw [bCls, col_eq_mulVec]
    have z1 : mk1 hs Z₁ TT (Z₁.Z.mulVec (eV r)) = 0 := by
      rw [firstQuotient_eq_zero_iff]
      refine ⟨eV r, ?_⟩
      show Z₁.Z.mulVec (eV r) - (TT * dgR hs (trO hs (eV (M := M) r (Fin.last r)))) • eV r = _
      simp [eV, trO_one]
    have z2 : mk1 hs Z₂ TT (Z₂.Z.mulVec (eV r)) = 0 := by
      rw [firstQuotient_eq_zero_iff]
      refine ⟨eV r, ?_⟩
      show Z₂.Z.mulVec (eV r) - (TT * dgR hs (trO hs (eV (M := M) r (Fin.last r)))) • eV r = _
      simp [eV, trO_one]
    refine mk_eq_of hs T T' TT hTT Zh₂ Z₂ hZ₂ hu₂ hG₂ ?_ ?_
    · rw [← e1, z1, z2, map_zero]
    · rw [e2, laG_b Zh₁ T T' Z₁ hZ₁ (unit_zzm hs Zh₁ T T' hu₁), laG_b Zh₂ T T' Z₂ hZ₂ (unit_zzm hs Zh₂ T T' hu₂),
        hkap]
  have hthe : θ (mk1 hs Z₁ TT (eV r)) = mk1 hs Z₂ TT (eV r) := by
    have hp : (mk1 hs Z₁ TT ((1 : M.R) • eV r + q2 hs • (0 : Fin (r + 1) → M.R)), mk1 hs Z₁ TT 0, (1 : M.R),
        laG (ZZm g Zh₁ T T') (0 : Fin (r + 1) → M.R)) ∈ Gam1 hs Z₁ TT (ZZm g Zh₁ T T') := ⟨0, 1, rfl⟩
    have hq : (θ (mk1 hs Z₁ TT ((1 : M.R) • eV r + q2 hs • (0 : Fin (r + 1) → M.R))), θ (mk1 hs Z₁ TT 0),
        (1 : M.R), laG (ZZm g Zh₁ T T') (0 : Fin (r + 1) → M.R)) ∈ Gam1 hs Z₂ TT (ZZm g Zh₂ T T') := by
      rw [← hM]; exact ⟨_, hp, rfl⟩
    obtain ⟨x, η, hx⟩ := hq
    simp only [Prod.mk.injEq] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    subst h3
    have hz : θ (mk1 hs Z₁ TT 0) = 0 := map_zero θ
    rw [hz, eq_comm, firstQuotient_eq_zero_iff] at h2
    have hx0 : x ∈ headCols Z₂.Z := by
      refine ker_fact hs T T' TT hTT Zh₂ Z₂ hZ₂ hu₂ hG₂ x ((firstQuotient_eq_zero_iff hs Z₂ TT x).2 h2) ?_
      rw [← h4, ← laGLin_apply (M := M) (ZZm g Zh₁ T T') 0, map_zero]
    simp only [one_smul, smul_zero, add_zero] at h1
    rw [h1, quotientMk_eq_iff_sub_mem_LL, add_sub_cancel_left]
    exact headCols_le_LL hs Z₂ TT (Submodule.smul_mem _ _ hx0)
  have he : γ (eCl Z₁.Z) = eCl Z₂.Z := by
    show γ₀ (eCl Z₁.Z) = eCl Z₂.Z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (γ₀ (eCl Z₁.Z))
    rw [← hx]
    obtain ⟨e1, e2⟩ := h₀ (eV r) x hx.symm
    refine mk_eq_of hs T T' TT hTT Zh₂ Z₂ hZ₂ hu₂ hG₂ ?_ ?_
    · rw [← e1, hthe]
    · rw [e2, laG_e, laG_e, hkap]
  exact ⟨⟨γ, hb, he⟩, fun l l₂ h => (h₀ l l₂ h).1⟩
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
