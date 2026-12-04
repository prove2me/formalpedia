-- Prove2me | Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeB
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:51:06.308267+00:00
-- url     : https://prove2.me/theorems/f5437169-388e-5a8e-b60f-82e4063bdae1
-- title:
--   Pc Bridge B
-- statement:
--   Definitions and structural lemmas for Pc Bridge B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeB.lean

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA
import Definitions.hex_42.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfIso
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_A5x3_mk_eq_zero
import Theorems.hex_53.hex_b6.Thm_Formalism_FourierDecayAlt_P_A5x3_smul_mk
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
namespace Formalism.L2.SG.Pf.PCount.BI
open Matrix
section Schur
variable {E : Type} [CommRing E] {m : ℕ} (Zm : Matrix (Fin (m + 1)) (Fin (m + 1)) E)
def hd : Matrix (Fin m) (Fin m) E := Zm.submatrix Fin.castSucc Fin.castSucc
def lc (a : Fin m) : E := Zm a.castSucc (Fin.last m)
def lr (b : Fin m) : E := Zm (Fin.last m) b.castSucc
theorem mulVec_castSucc (w : Fin (m + 1) → E) (a : Fin m) :
    (Zm *ᵥ w) a.castSucc = (hd Zm *ᵥ fun b => w b.castSucc) a + lc Zm a * w (Fin.last m) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, hd, lc, submatrix_apply]
theorem mulVec_last (w : Fin (m + 1) → E) :
    (Zm *ᵥ w) (Fin.last m) = lr Zm ⬝ᵥ (fun b => w b.castSucc) + Zm (Fin.last m) (Fin.last m) * w (Fin.last m) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, lr]
theorem schur_identity (hZ : IsUnit Zm.det) (hY : IsUnit (hd Zm).det) (v : Fin (m + 1) → E) :
    lr Zm ⬝ᵥ ((hd Zm)⁻¹ *ᵥ fun a => v a.castSucc) +
      (Zm (Fin.last m) (Fin.last m) - lr Zm ⬝ᵥ ((hd Zm)⁻¹ *ᵥ lc Zm)) * (Zm⁻¹ *ᵥ v) (Fin.last m) = v (Fin.last m) := by
  set w := Zm⁻¹ *ᵥ v with hw
  have hZw : Zm *ᵥ w = v := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hZ, one_mulVec]

  have hh : (fun a => v a.castSucc) = hd Zm *ᵥ (fun b => w b.castSucc) + w (Fin.last m) • lc Zm := by
    funext a
    rw [← hZw, mulVec_castSucc]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hl : v (Fin.last m) = lr Zm ⬝ᵥ (fun b => w b.castSucc) + Zm (Fin.last m) (Fin.last m) * w (Fin.last m) := by
    rw [← hZw, mulVec_last]
  rw [hh, mulVec_add, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hY, one_mulVec, dotProduct_add,
    dotProduct_smul, hl]
  simp only [smul_eq_mul]
  ring
end Schur
section Model
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Formalism.MainNotions.S.Loc.Model F E)
  {m : ℕ}
abbrev toE {k : ℕ} (x : Fin k → M.R) : Fin k → E := fun j => (x j : E)
abbrev alQ (Y : M.Mat m) (row : Fin m → M.R) : M.Cok Y →ₗ[M.R] Qt M.R := M.linQ Y row
abbrev lamQ (Z : M.Mat (m + 1)) : M.Cok Z →ₗ[M.R] Qt M.R := M.lam Z
theorem linQ_mk (Y : M.Mat m) (row : Fin m → M.R) (x : Fin m → M.R) :
    alQ M Y row (Submodule.Quotient.mk x) =
      (Rs M.R).mkQ (toE M row ⬝ᵥ ((Y.Z.map M.R.subtype)⁻¹ *ᵥ toE M x)) := by rfl
theorem lam_mk (Z : M.Mat (m + 1)) (v : Fin (m + 1) → M.R) :
    lamQ M Z (Submodule.Quotient.mk v) = (Rs M.R).mkQ (((Z.Z.map M.R.subtype)⁻¹ *ᵥ toE M v) (Fin.last m)) := by rfl
variable (Y : M.Mat m) (Z : M.Mat (m + 1)) (be al : Fin m → M.R)
  (hY : ∀ a b : Fin m, (Y.Z a b : E) = Z.Z.map M.R.subtype a.castSucc b.castSucc)
  (hbe : ∀ a : Fin m, (be a : E) = Z.Z.map M.R.subtype a.castSucc (Fin.last m))
  (hal : ∀ a : Fin m, (al a : E) = Z.Z.map M.R.subtype (Fin.last m) a.castSucc)
  (u : E) (hu : IsUnit u)
  (hsch : Z.Z.map M.R.subtype (Fin.last m) (Fin.last m) -
    lr (Z.Z.map M.R.subtype) ⬝ᵥ ((hd (Z.Z.map M.R.subtype))⁻¹ *ᵥ lc (Z.Z.map M.R.subtype)) = u)
include hY in
theorem hd_eq : hd (Z.Z.map M.R.subtype) = Y.Z.map M.R.subtype := by
  ext a b
  exact (hY a b).symm
include hbe in
theorem lc_eq : lc (Z.Z.map M.R.subtype) = toE M be := by
  funext a
  exact (hbe a).symm
include hal in
theorem lr_eq : lr (Z.Z.map M.R.subtype) = toE M al := by
  funext a
  exact (hal a).symm
include hY hbe hal hsch in
theorem hb_corner : alQ M Y al (Submodule.Quotient.mk be) + (Rs M.R).mkQ u = 0 := by
  rw [linQ_mk, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨Z.Z (Fin.last m) (Fin.last m), ?_⟩
  rw [← hsch, hd_eq M Y Z hY, lc_eq M Z be hbe, lr_eq M Z al hal]
  simp only [Algebra.linearMap_apply]
  rw [add_sub_cancel]
  rfl
include hY hbe hal hsch in

theorem schur_M (v : Fin (m + 1) → E) :
    toE M al ⬝ᵥ ((Y.Z.map M.R.subtype)⁻¹ *ᵥ fun a => v a.castSucc) + u * ((Z.Z.map M.R.subtype)⁻¹ *ᵥ v) (Fin.last m) =
      v (Fin.last m) := by
  have hYu : IsUnit (hd (Z.Z.map M.R.subtype)).det := by
    rw [hd_eq M Y Z hY]
    exact Y.unit
  have h := schur_identity (Z.Z.map M.R.subtype) Z.unit hYu v
  rw [hsch, hd_eq M Y Z hY, lr_eq M Z al hal] at h
  exact h
end Model
section Theta
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Formalism.MainNotions.S.Loc.Model F E)
  {m : ℕ} (Y : M.Mat m) (Z : M.Mat (m + 1)) (be al : Fin m → M.R)
  (hY : ∀ a b : Fin m, (Y.Z a b : E) = Z.Z.map M.R.subtype a.castSucc b.castSucc)
  (hbe : ∀ a : Fin m, (be a : E) = Z.Z.map M.R.subtype a.castSucc (Fin.last m))
  (hal : ∀ a : Fin m, (al a : E) = Z.Z.map M.R.subtype (Fin.last m) a.castSucc)
  (u : E) (hu : IsUnit u)
  (hsch : Z.Z.map M.R.subtype (Fin.last m) (Fin.last m) -
    lr (Z.Z.map M.R.subtype) ⬝ᵥ ((hd (Z.Z.map M.R.subtype))⁻¹ *ᵥ lc (Z.Z.map M.R.subtype)) = u)
def thetaRaw : (Fin (m + 1) → M.R) →ₗ[M.R] M.Cok Y × E :=
  LinearMap.prod ((Submodule.mkQ (LinearMap.range Y.Z.mulVecLin)).comp (LinearMap.funLeft M.R M.R Fin.castSucc))
    ((LinearMap.mulLeft M.R u).comp ((LinearMap.proj (R := M.R) (φ := fun _ : Fin (m + 1) => E) (Fin.last m)).comp
      ((((Z.Z.map M.R.subtype)⁻¹).mulVecLin.restrictScalars M.R).comp
        (LinearMap.compLeft (Algebra.linearMap M.R E) (Fin (m + 1))))))
theorem thetaRaw_apply (v : Fin (m + 1) → M.R) :
    thetaRaw M Y Z u v = (Submodule.Quotient.mk (fun a => v a.castSucc),
      u * ((Z.Z.map M.R.subtype)⁻¹ *ᵥ toE M v) (Fin.last m)) := rfl
include hY hbe hal hsch in
theorem thetaRaw_mem (v : Fin (m + 1) → M.R) : thetaRaw M Y Z u v ∈ NF (alQ M Y al) := by
  show _ ∈ LinearMap.ker _
  rw [LinearMap.mem_ker, thetaRaw_apply]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  rw [linQ_mk, ← map_add, schur_M M Y Z be al hY hbe hal u hsch (toE M v), Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨v (Fin.last m), rfl⟩
def thetaN : (Fin (m + 1) → M.R) →ₗ[M.R] NF (alQ M Y al) :=
  LinearMap.codRestrict _ (thetaRaw M Y Z u) (thetaRaw_mem M Y Z be al hY hbe hal u hsch)
def Theta : (Fin (m + 1) → M.R) →ₗ[M.R] CG (alQ M Y al) (Submodule.Quotient.mk be) u
    (hb_corner M Y Z be al hY hbe hal u hsch) :=
  (Submodule.mkQ _).comp (thetaN M Y Z be al hY hbe hal u hsch)
theorem Theta_apply (v : Fin (m + 1) → M.R) :
    Theta M Y Z be al hY hbe hal u hsch v =
      Submodule.Quotient.mk ⟨thetaRaw M Y Z u v, thetaRaw_mem M Y Z be al hY hbe hal u hsch v⟩ := rfl
include hY hbe hal hsch in
theorem Theta_surjective : Function.Surjective (Theta M Y Z be al hY hbe hal u hsch) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H p =>
    obtain ⟨⟨c, e⟩, hce⟩ := p
    induction c using Submodule.Quotient.induction_on with
    | H x =>
      have hce' := hce
      change _ ∈ LinearMap.ker _ at hce'
      rw [LinearMap.mem_ker] at hce'
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply] at hce'
      rw [linQ_mk, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hce'
      obtain ⟨r, hr⟩ := hce'
      change ((r : M.R) : E) = _ at hr
      refine ⟨Fin.snoc (α := fun _ => M.R) x r, ?_⟩
      rw [Theta_apply]
      congr 1
      apply Subtype.ext
      show thetaRaw M Y Z u (Fin.snoc (α := fun _ => M.R) x r) = (Submodule.Quotient.mk x, e)
      rw [thetaRaw_apply]
      have hs := schur_M M Y Z be al hY hbe hal u hsch (toE M (Fin.snoc (α := fun _ => M.R) x r))
      simp only [toE, Fin.snoc_castSucc, Fin.snoc_last] at hs
      refine Prod.ext ?_ ?_
      · show Submodule.Quotient.mk (fun a => Fin.snoc (α := fun _ => M.R) x r a.castSucc) =
          Submodule.Quotient.mk x
        congr 1
        funext a
        simp
      · show u * _ = e
        linear_combination hs + hr
end Theta
section Ker
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Formalism.MainNotions.S.Loc.Model F E)
  {m : ℕ} (Y : M.Mat m) (Z : M.Mat (m + 1)) (be al : Fin m → M.R)
  (hY : ∀ a b : Fin m, (Y.Z a b : E) = Z.Z.map M.R.subtype a.castSucc b.castSucc)
  (hbe : ∀ a : Fin m, (be a : E) = Z.Z.map M.R.subtype a.castSucc (Fin.last m))
  (hal : ∀ a : Fin m, (al a : E) = Z.Z.map M.R.subtype (Fin.last m) a.castSucc)
  (u : E) (hu : IsUnit u)
  (hsch : Z.Z.map M.R.subtype (Fin.last m) (Fin.last m) -
    lr (Z.Z.map M.R.subtype) ⬝ᵥ ((hd (Z.Z.map M.R.subtype))⁻¹ *ᵥ lc (Z.Z.map M.R.subtype)) = u)
theorem toE_mulVec {k : ℕ} (A : Matrix (Fin k) (Fin k) M.R) (x : Fin k → M.R) :
    toE M (A *ᵥ x) = A.map M.R.subtype *ᵥ toE M x := by
  funext j
  simp [toE, mulVec, dotProduct]
theorem toE_inj {k : ℕ} {x y : Fin k → M.R} (h : toE M x = toE M y) : x = y := by
  funext j
  exact Subtype.ext (congrFun h j)
include hY hbe in

theorem head_rows (x : Fin (m + 1) → M.R) :
    toE M (fun a => (Z.Z *ᵥ x) a.castSucc) = Y.Z.map M.R.subtype *ᵥ toE M (fun a => x a.castSucc) +
      (x (Fin.last m) : E) • toE M be := by
  funext a
  have h1 := mulVec_castSucc (Z.Z.map M.R.subtype) (toE M x) a
  have h2 : toE M (fun a => (Z.Z *ᵥ x) a.castSucc) a = (Z.Z.map M.R.subtype *ᵥ toE M x) a.castSucc :=
    congrFun (toE_mulVec M Z.Z x) a.castSucc
  rw [h2, h1, hd_eq M Y Z hY, lc_eq M Z be hbe]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
include hY hbe hal hsch hu in
theorem Theta_ker : LinearMap.ker (Theta M Y Z be al hY hbe hal u hsch) = LinearMap.range Z.Z.mulVecLin := by
  have hZu := Z.unit
  have hYu := Y.unit

  have hhead : ∀ w : Fin (m + 1) → E, (fun a => (Z.Z.map M.R.subtype *ᵥ w) a.castSucc) =
      Y.Z.map M.R.subtype *ᵥ (fun b => w b.castSucc) + w (Fin.last m) • toE M be := by
    intro w
    funext a
    rw [mulVec_castSucc, hd_eq M Y Z hY, lc_eq M Z be hbe]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker, Theta_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton] at hv
    obtain ⟨t, ht⟩ := hv
    have h1 : t • ((Submodule.Quotient.mk be : M.Cok Y), u) = thetaRaw M Y Z u v := congrArg Subtype.val ht
    rw [thetaRaw_apply, Prod.smul_mk] at h1
    obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1

    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h1a
    obtain ⟨y, hy⟩ := h1a
    rw [mulVecLin_apply] at hy

    set W := (Z.Z.map M.R.subtype)⁻¹ *ᵥ toE M v with hW
    have hWl : W (Fin.last m) = (t : E) := by
      have h2 : u * W (Fin.last m) = u * (t : E) := by
        rw [← h1b]
        show _ = u * ((t : M.R) : E)
        rw [Subring.smul_def, smul_eq_mul, mul_comm]
      exact hu.mul_left_cancel h2
    have hZW : Z.Z.map M.R.subtype *ᵥ W = toE M v := by
      rw [hW, mulVec_mulVec, mul_nonsing_inv _ hZu, one_mulVec]
    have hWh : (fun b => W b.castSucc) = toE M (-y) := by
      have h3 := hhead W
      rw [hZW] at h3
      have hvh : (fun a => v a.castSucc) = Y.Z *ᵥ (-y) + t • be := by
        rw [mulVec_neg, hy]
        abel
      have h4 : toE M (fun a => v a.castSucc) = Y.Z.map M.R.subtype *ᵥ toE M (-y) + (t : E) • toE M be := by
        rw [hvh, ← toE_mulVec]
        funext a
        simp [toE, Subring.smul_def]
      have h5 : Y.Z.map M.R.subtype *ᵥ ((fun b => W b.castSucc) - toE M (-y)) = 0 := by
        rw [mulVec_sub]
        have h6 : (fun a => toE M v a.castSucc) = toE M (fun a => v a.castSucc) := rfl
        rw [h6, h4, hWl] at h3
        rw [← add_right_cancel h3, sub_self]
      have h7 := congrArg ((Y.Z.map M.R.subtype)⁻¹ *ᵥ ·) h5
      simp only [mulVec_mulVec, nonsing_inv_mul _ hYu, one_mulVec, mulVec_zero] at h7
      exact sub_eq_zero.mp h7
    refine ⟨Fin.snoc (α := fun _ => M.R) (-y) t, ?_⟩
    rw [mulVecLin_apply]
    apply toE_inj M
    rw [toE_mulVec]
    have hx : toE M (Fin.snoc (α := fun _ => M.R) (-y) t) = W := by
      funext j
      refine Fin.lastCases ?_ (fun b => ?_) j
      · simp [toE, hWl]
      · simp only [toE, Fin.snoc_castSucc]
        exact (congrFun hWh b).symm
    rw [hx, hZW]
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Theta_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton]
    refine ⟨x (Fin.last m), ?_⟩
    apply Subtype.ext
    show x (Fin.last m) • ((Submodule.Quotient.mk be : M.Cok Y), u) = thetaRaw M Y Z u (Z.Z.mulVecLin x)
    rw [thetaRaw_apply, Prod.smul_mk, mulVecLin_apply]
    refine Prod.ext ?_ ?_
    · show x (Fin.last m) • (Submodule.Quotient.mk be : M.Cok Y) =
        Submodule.Quotient.mk (fun a => (Z.Z *ᵥ x) a.castSucc)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      refine ⟨-(fun a => x a.castSucc), ?_⟩
      have hh := head_rows M Y Z be hY hbe x
      apply toE_inj M
      rw [mulVecLin_apply, toE_mulVec]
      have e1 : toE M (x (Fin.last m) • be - fun a => (Z.Z *ᵥ x) a.castSucc) =
          (x (Fin.last m) : E) • toE M be - toE M (fun a => (Z.Z *ᵥ x) a.castSucc) := by
        funext a
        simp [toE, Subring.smul_def]
      have e2 : toE M (-(fun a => x a.castSucc)) = -toE M (fun a => x a.castSucc) := by
        funext a
        simp [toE]
      rw [e1, e2, hh, mulVec_neg]
      abel
    · show x (Fin.last m) • u = u * ((Z.Z.map M.R.subtype)⁻¹ *ᵥ toE M (Z.Z *ᵥ x)) (Fin.last m)
      rw [toE_mulVec, mulVec_mulVec, nonsing_inv_mul _ hZu, one_mulVec, Subring.smul_def, smul_eq_mul,
        mul_comm]
end Ker
section Final
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Formalism.MainNotions.S.Loc.Model F E)
  {m : ℕ} (Y : M.Mat m) (Z : M.Mat (m + 1)) (be al : Fin m → M.R)
  (hY : ∀ a b : Fin m, (Y.Z a b : E) = Z.Z.map M.R.subtype a.castSucc b.castSucc)
  (hbe : ∀ a : Fin m, (be a : E) = Z.Z.map M.R.subtype a.castSucc (Fin.last m))
  (hal : ∀ a : Fin m, (al a : E) = Z.Z.map M.R.subtype (Fin.last m) a.castSucc)
  (u : E) (hu : IsUnit u)
  (hsch : Z.Z.map M.R.subtype (Fin.last m) (Fin.last m) -
    lr (Z.Z.map M.R.subtype) ⬝ᵥ ((hd (Z.Z.map M.R.subtype))⁻¹ *ᵥ lc (Z.Z.map M.R.subtype)) = u)
def thetaEquiv : M.Cok Z ≃ₗ[M.R] CG (alQ M Y al) (Submodule.Quotient.mk be) u (hb_corner M Y Z be al hY hbe hal u hsch) :=
  (Submodule.quotEquivOfEq _ _ (Theta_ker M Y Z be al hY hbe hal u hu hsch).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (Theta_surjective M Y Z be al hY hbe hal u hsch))
def thetaIso : IsoT M.R (M.eCls Z) (eG (alQ M Y al) (Submodule.Quotient.mk be) u (hb_corner M Y Z be al hY hbe hal u hsch))
    (lamQ M Z) (lamG (alQ M Y al) (Submodule.Quotient.mk be) u (hb_corner M Y Z be al hY hbe hal u hsch) hu) :=
  ⟨thetaEquiv M Y Z be al hY hbe hal u hu hsch, by
    show Theta M Y Z be al hY hbe hal u hsch (Pi.single (Fin.last m) 1) = _
    rw [Theta_apply]
    unfold eG
    congr 1
    apply Subtype.ext
    show thetaRaw M Y Z u (Pi.single (Fin.last m) 1) = ((0 : M.Cok Y), (1 : E))
    rw [thetaRaw_apply]
    have h := schur_M M Y Z be al hY hbe hal u hsch (toE M (Pi.single (Fin.last m) 1))
    have e1 : (fun a : Fin m => (Pi.single (Fin.last m) (1 : M.R) : Fin (m + 1) → M.R) a.castSucc) = 0 := by
      funext a; simp [Fin.castSucc_ne_last]
    have e2 : (fun a : Fin m => toE M (Pi.single (Fin.last m) (1 : M.R)) a.castSucc) = 0 := by
      funext a; simp [toE, Fin.castSucc_ne_last]
    rw [e2, mulVec_zero, dotProduct_zero, zero_add] at h
    simp only [toE, Pi.single_eq_same, OneMemClass.coe_one] at h
    rw [e1, h]
    rfl,
  fun c => by
    induction c using Submodule.Quotient.induction_on with
    | H v =>
      show lamG (alQ M Y al) (Submodule.Quotient.mk be) u (hb_corner M Y Z be al hY hbe hal u hsch) hu
        (Theta M Y Z be al hY hbe hal u hsch v) = lamQ M Z (Submodule.Quotient.mk v)
      rw [Theta_apply, lamG_mk, lam_mk]
      show (Rs M.R).mkQ (((hu.unit⁻¹ : Eˣ) : E) * (u * _)) = _
      rw [← mul_assoc, show ((hu.unit⁻¹ : Eˣ) : E) * u = 1 by simp, one_mul]
      rfl⟩
end Final
section SchurEq
variable {E : Type} [CommRing E] {m : ℕ}
end SchurEq
end Formalism.L2.SG.Pf.PCount.BI


