-- Prove2me | Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:13:33.546364+00:00
-- url     : https://prove2.me/theorems/89742092-27f2-5d1c-877e-fad3886c3160
-- title:
--   Continuous Split Inv
-- statement:
--   Definitions and structural lemmas for Continuous Split Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContinuousSplitInv.lean

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fe.hex_2f.Thm_Formalism_IndefR_Eqv_infMat_thetaC
import Theorems.hex_ee.hex_43.Thm_Formalism_IndefR_Eqv_matA_unitary
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)
theorem unitary_mul (τ : D.what₂.Tau) {g g' : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hg : gᴴ * gramAt D V τ * g = gramAt D V τ) (hg' : g'ᴴ * gramAt D V τ * g' = gramAt D V τ) :
    (g * g')ᴴ * gramAt D V τ * (g * g') = gramAt D V τ := by
  rw [Matrix.conjTranspose_mul,
    show g'ᴴ * gᴴ * gramAt D V τ * (g * g') = g'ᴴ * (gᴴ * gramAt D V τ * g) * g' by
      simp only [Matrix.mul_assoc],
    hg, hg']
theorem unitary_one (τ : D.what₂.Tau) : (1 : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * gramAt D V τ * 1 = gramAt D V τ := by
  simp
section Line
variable {m n : ℕ}
def lineF (τ : D.what₂.Tau) (z : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) : Datum.Mx D m n :=
  Matrix.of fun i j => glueA D (splitInv D fun τ' => if τ' = τ then (t : ℂ) * z i j else 0) 0
theorem psi_lineF (τ τ' : D.what₂.Tau) (z : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    (lineF D τ z t).map (psiT D τ') = if τ' = τ then (t : ℂ) • z else 0 := by
  ext i j
  simp only [lineF, Matrix.map_apply, Matrix.of_apply, psiT_glueA]
  split_ifs <;> simp
theorem fin_lineF (τ : D.what₂.Tau) (z : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) : (lineF D τ z t).map (finPart D) = 0 := by
  ext i j
  simp [lineF, finPart_glueA]
def lineL (τ : D.what₂.Tau) (z : Matrix (Fin m) (Fin n) ℂ) : ℝ →+ Datum.Mx D m n where
  toFun := lineF D τ z
  map_zero' := by
    apply mat_ext D
    · intro τ'
      rw [psi_lineF, Matrix.map_zero _ (map_zero _)]
      split_ifs <;> simp
    · rw [fin_lineF, Matrix.map_zero _ (map_zero _)]
  map_add' s t := by
    apply mat_ext D
    · intro τ'
      rw [Matrix.map_add _ (map_add _), psi_lineF, psi_lineF, psi_lineF]
      split_ifs
      · push_cast; rw [add_smul]
      · simp
    · rw [Matrix.map_add _ (map_add _), fin_lineF, fin_lineF, fin_lineF, add_zero]
end Line
section Fam
variable (V : HSp D)
def famM (gs : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) (AE D) :=
  Matrix.of fun i j => glueA D (splitInv D fun τ => gs τ i j)
    ((1 : Matrix (Fin V.rank) (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E)) i j)
theorem psi_famM (gs : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (τ : D.what₂.Tau) :
    (famM D V gs).map (psiT D τ) = gs τ := by
  ext i j
  simp [famM, psiT_glueA]
theorem fin_famM (gs : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) : (famM D V gs).map (finPart D) = 1 := by
  ext i j
  simp [famM, finPart_glueA]
theorem famM_mul (gs gs' : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    famM D V (gs * gs') = famM D V gs * famM D V gs' := by
  apply mat_ext D
  · intro τ
    rw [Matrix.map_mul, psi_famM, psi_famM, psi_famM]
    rfl
  · rw [Matrix.map_mul, fin_famM, fin_famM, fin_famM, mul_one]
theorem famM_one : famM D V 1 = 1 := by
  apply mat_ext D
  · intro τ
    rw [psi_famM, Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
  · rw [fin_famM, Matrix.map_one _ (map_zero _) (map_one _)]
def IsUnitFam (gs : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) : Prop :=
  ∀ τ, (gs τ)ᴴ * gramAt D V τ * gs τ = gramAt D V τ
theorem famM_unitary (gs : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (hgs : IsUnitFam D V gs) :
    Formalism.UG.cT (sigR (AF D.host.F) D.sp.cm.sig) (famM D V gs) * JR (AF D.host.F) V.gram * famM D V gs =
      JR (AF D.host.F) V.gram := by
  apply mat_ext D
  · intro τ
    rw [Matrix.map_mul, Matrix.map_mul, cT_map_psiT, JR_map_psiT, psi_famM]
    exact hgs τ
  · rw [Matrix.map_mul, Matrix.map_mul, cT_map_fin, JR_map_fin, fin_famM, Formalism.UG.cT_one, Matrix.one_mul, Matrix.mul_one]
def famH (gs : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (hgs : IsUnitFam D V gs) : GA D V :=
  (⟨⟨famM D V gs, famM D V (fun τ => ginv D V τ (gs τ)),
      by rw [← famM_mul]; convert famM_one D V; funext τ; exact mul_ginv D V τ (gs τ) (hgs τ),
      by rw [← famM_mul]; convert famM_one D V; funext τ; exact ginv_mul D V τ (gs τ) (hgs τ)⟩,
    famM_unitary D V gs hgs⟩ : HR (AF D.host.F) D.sp.cm.sig V.gram)
theorem infMat_unitary' (h : GA D V) : IsUnitFam D V fun τ => infMat D.sp.cm.sig V.gram (thetaC D τ) h := by
  intro τ
  have hu := congrArg (fun M => M.map (psiT D τ)) (matA_unitary D V h)
  simp only [Matrix.map_mul, cT_map_psiT, JR_map_psiT] at hu
  show (infMat D.sp.cm.sig V.gram (thetaC D τ) h)ᴴ * gramAt D V τ * infMat D.sp.cm.sig V.gram (thetaC D τ) h = _
  rw [infMat_thetaC]
  exact hu
def infOnly (h : GA D V) : GA D V := famH D V _ (infMat_unitary' D V h)
end Fam
end Formalism.IndefR.Eqv
end


