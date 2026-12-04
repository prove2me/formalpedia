-- Prove2me | Definitions.hex_b3.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:34:55.50115+00:00
-- url     : https://prove2.me/theorems/b357f7e8-5a61-532e-ac9a-ea9c365e9e5d
-- title:
--   Fin Levi
-- statement:
--   Definitions and structural lemmas for Fin Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/FinLevi.lean

import Mathlib
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e7.hex_3e.Thm_Formalism_L2_SG_Pf_Level_PW_e
import Theorems.hex_fd.hex_02.Thm_Formalism_L2_SG_Pf_Level_e_mem_span
import Theorems.hex_6a.hex_e5.Thm_Formalism_L2_SG_Pf_Vanish2_hE_f_e
import Theorems.hex_4b.hex_ae.Thm_Formalism_L2_SG_Pf_Vanish2_hermitian_f_z_zero
import Theorems.hex_fc.hex_09.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_incl
import Theorems.hex_ea.hex_d1.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_sub_right
import Theorems.hex_c9.hex_7e.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_symm
import Theorems.hex_14.hex_1c.Thm_Formalism_L2_SG_Pf_unitaryCongruence_inv_e
import Theorems.hex_10.hex_15.Thm_Formalism_L2_SG_Pf_unitaryCongruence_pres
import Theorems.hex_bb.hex_98.Thm_Formalism_L2_SG_PoincareInHH_Cut_adelicHermitian_hyperbolicF_anisotropic_eq_zero
import Theorems.hex_9b.hex_8a.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_f_e
import Theorems.hex_e7.hex_b7.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_incl
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_4d.hex_61.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_mem_span
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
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
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open scoped TensorProduct
open Matrix
namespace Formalism.L2.SG.Pf.FinLeviPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf
section Form
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
abbrev eA : Fin D.R.rS → VA X.B.I := fun a => incl X.B.I (X.eR a)
abbrev fA : Fin D.R.rS → VA X.B.I := fun a => incl X.B.I (X.fR a)
abbrev zA : VA X.B.I := incl X.B.I (X.zR u)
def zinv : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F :=
  Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) ((Level.hE X (X.zR u) (X.zR u))⁻¹)
theorem hermitian_z_normalized : zinv X u * hA X.B.I (zA X u) (zA X u) = 1 := by
  rw [unitaryCongruence.hA_incl, zinv, ← map_mul]
  rw [show Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.zR u) (X.zR u) = Level.hE X (X.zR u) (X.zR u) from rfl,
    inv_mul_cancel₀ (Level.hE_z_z_ne X u), map_one]
theorem hA_e_e (a b : Fin D.R.rS) : hA X.B.I (eA X a) (eA X b) = 0 := by
  have h := Level.hE_e_e X a b; unfold Level.hE at h; rw [unitaryCongruence.hA_incl, h, map_zero]
theorem hA_f_f (a b : Fin D.R.rS) : hA X.B.I (fA X a) (fA X b) = 0 := by
  have h := Level.hE_f_f X a b; unfold Level.hE at h; rw [unitaryCongruence.hA_incl, h, map_zero]
theorem hA_e_f (a b : Fin D.R.rS) : hA X.B.I (eA X a) (fA X b) = if a = b then 1 else 0 := by
  have h := Level.hE_e_f X a b; unfold Level.hE at h; rw [unitaryCongruence.hA_incl, h]; split_ifs <;> simp
theorem hA_f_e (a b : Fin D.R.rS) : hA X.B.I (fA X a) (eA X b) = if b = a then 1 else 0 := by
  have h := Level.hE_f_e X a b; unfold Level.hE at h; rw [unitaryCongruence.hA_incl, h]; split_ifs <;> simp
theorem adelicHermitian_hyperbolicE_anisotropic_eq_zero (a : Fin D.R.rS) : hA X.B.I (eA X a) (zA X u) = 0 := by
  have h := Level.hermitian_e_z_zero X u a; unfold Level.hE at h; rw [unitaryCongruence.hA_incl, h, map_zero]
theorem adelicHermitian_hyperbolicF_anisotropic_eq_zero (a : Fin D.R.rS) : hA X.B.I (fA X a) (zA X u) = 0 := by
  have h := Level.hermitian_f_z_zero X u a; unfold Level.hE at h; rw [unitaryCongruence.hA_incl, h, map_zero]
theorem hA_z_e (a : Fin D.R.rS) : hA X.B.I (zA X u) (eA X a) = 0 := by
  have h := Level.hE_z_e X u a; unfold Level.hE at h; rw [unitaryCongruence.hA_incl, h, map_zero]
theorem hA_z_f (a : Fin D.R.rS) : hA X.B.I (zA X u) (fA X a) = 0 := by
  have h := Level.hE_z_f X u a; unfold Level.hE at h; rw [unitaryCongruence.hA_incl, h, map_zero]
theorem hA_sub_right (x y y' : VA X.B.I) : hA X.B.I x (y - y') = hA X.B.I x y - hA X.B.I x y' := by
  simp only [hA, Formalism.UG.hform, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem hA_zero_left (y : VA X.B.I) : hA X.B.I 0 y = 0 := by
  simp [hA, Formalism.UG.hform]
theorem hA_smul_right_lemma (x y : VA X.B.I) (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) :
    hA X.B.I x (c • y) = c * hA X.B.I x y := by
  simp only [hA, Formalism.UG.hform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem hA_add_right_lemma_2 (x y y' : VA X.B.I) : hA X.B.I x (y + y') = hA X.B.I x y + hA X.B.I x y' := by
  simp only [hA, Formalism.UG.hform, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem hA_zero_right_lemma_7 (x : VA X.B.I) : hA X.B.I x 0 = 0 := by
  simp [hA, Formalism.UG.hform]
theorem hA_sum_right_lemma_3 {ι : Type*} (s : Finset ι) (x : VA X.B.I) (f : ι → VA X.B.I) :
    hA X.B.I x (∑ i ∈ s, f i) = ∑ i ∈ s, hA X.B.I x (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, hA_zero_right_lemma_7]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hA_add_right_lemma_2, ih]
theorem hA_add_left_lemma_4 (x x' y : VA X.B.I) : hA X.B.I (x + x') y = hA X.B.I x y + hA X.B.I x' y := by
  simp only [hA, Formalism.UG.hform, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
theorem hA_sum_left_lemma_5 {ι : Type*} (s : Finset ι) (f : ι → VA X.B.I) (y : VA X.B.I) :
    hA X.B.I (∑ i ∈ s, f i) y = ∑ i ∈ s, hA X.B.I (f i) y := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, hA_zero_left]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hA_add_left_lemma_4, ih]
theorem hA_smul_left_zero_lemma_6 (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (x y : VA X.B.I)
    (h : hA X.B.I x y = 0) : hA X.B.I (c • x) y = 0 := by
  simp only [hA, Formalism.UG.hform, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc] at h ⊢
  simp only [← Finset.mul_sum] at h ⊢
  first
  | rw [h, mul_zero]
  | simp [h]
theorem hA_symm_zero {x y : VA X.B.I} (h : hA X.B.I x y = 0) : hA X.B.I y x = 0 := by
  rw [unitaryCongruence.hA_symm, h, map_zero]
def PWl : VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] VA X.B.I :=
  LinearMap.id - ∑ a, (unitaryCongruence.hL X.B.I (fA X a)).smulRight (eA X a) -
    ∑ a, (unitaryCongruence.hL X.B.I (eA X a)).smulRight (fA X a) -
    (zinv X u • unitaryCongruence.hL X.B.I (zA X u)).smulRight (zA X u)
theorem PWl_apply (y : VA X.B.I) : PWl X u y = y - ∑ a, hA X.B.I (fA X a) y • eA X a -
    ∑ a, hA X.B.I (eA X a) y • fA X a - (zinv X u * hA X.B.I (zA X u) y) • zA X u := by
  first
  | rfl
  | (simp only [PWl, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coeFn_sum, Finset.sum_apply,
      LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]; rfl)
  | simp [PWl, unitaryCongruence.hL, LinearMap.smulRight_apply]
theorem hA_e_PW (a : Fin D.R.rS) (y : VA X.B.I) : hA X.B.I (eA X a) (PWl X u y) = 0 := by
  rw [PWl_apply]
  simp [hA_sub_right, hA_sum_right_lemma_3, hA_smul_right_lemma, hA_e_e, hA_e_f, adelicHermitian_hyperbolicE_anisotropic_eq_zero]
theorem hA_f_PW (a : Fin D.R.rS) (y : VA X.B.I) : hA X.B.I (fA X a) (PWl X u y) = 0 := by
  rw [PWl_apply]
  simp [hA_sub_right, hA_sum_right_lemma_3, hA_smul_right_lemma, hA_f_f, hA_f_e, adelicHermitian_hyperbolicF_anisotropic_eq_zero]
theorem hA_z_PW (y : VA X.B.I) : hA X.B.I (zA X u) (PWl X u y) = 0 := by
  rw [PWl_apply]
  simp only [hA_sub_right, hA_sum_right_lemma_3, hA_smul_right_lemma, hA_z_e, hA_z_f, mul_zero, Finset.sum_const_zero,
    sub_zero]
  linear_combination (-(hA X.B.I (zA X u) y)) * hermitian_z_normalized X u
theorem PW_fix (w : VA X.B.I) (he : ∀ a, hA X.B.I (eA X a) w = 0) (hf : ∀ a, hA X.B.I (fA X a) w = 0)
    (hz : hA X.B.I (zA X u) w = 0) : PWl X u w = w := by
  rw [PWl_apply]
  simp [he, hf, hz]
theorem PW_idem (y : VA X.B.I) : PWl X u (PWl X u y) = PWl X u y := by
  exact PW_fix X u (PWl X u y) (fun a => hA_e_PW X u a y) (fun a => hA_f_PW X u a y) (hA_z_PW X u y)
theorem PW_sub_self (y : VA X.B.I) : PWl X u (y - PWl X u y) = 0 := by
  rw [map_sub, PW_idem X u y, sub_self]
theorem PW_e (b : Fin D.R.rS) : PWl X u (eA X b) = 0 := by
  rw [PWl_apply]
  simp [hA_f_e, hA_e_e, hA_z_e]
theorem PW_span (s : VA X.B.I)
    (hs : s ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X))) : PWl X u s = 0 := by
  first
  | (induction hs using Submodule.span_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact PW_e X u a
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, hx, smul_zero])
  | (refine Submodule.span_induction hs ?_ ?_ ?_ ?_
      · rintro x ⟨a, rfl⟩
        exact PW_e X u a
      · exact map_zero _
      · intro x y hx hy
        rw [map_add, hx, hy, add_zero]
      · intro c x hx
        rw [map_smul, hx, smul_zero])
theorem sub_PW (y : VA X.B.I) : y - PWl X u y = ∑ a, hA X.B.I (fA X a) y • eA X a +
    ∑ a, hA X.B.I (eA X a) y • fA X a + (zinv X u * hA X.B.I (zA X u) y) • zA X u := by
  rw [PWl_apply]
  abel
theorem hA_perp_sub (p y : VA X.B.I) (he : ∀ a, hA X.B.I (eA X a) p = 0)
    (hf : ∀ a, hA X.B.I (fA X a) p = 0) (hz : hA X.B.I (zA X u) p = 0) :
    hA X.B.I (y - PWl X u y) p = 0 ∧ hA X.B.I p (y - PWl X u y) = 0 := by
  have hpe : ∀ a, hA X.B.I p (eA X a) = 0 := fun a => hA_symm_zero X (he a)
  have hpf : ∀ a, hA X.B.I p (fA X a) = 0 := fun a => hA_symm_zero X (hf a)
  have hpz : hA X.B.I p (zA X u) = 0 := hA_symm_zero X hz
  rw [sub_PW]
  constructor
  · simp only [hA_add_left_lemma_4, hA_sum_left_lemma_5, hA_smul_left_zero_lemma_6, he, hf, hz, Finset.sum_const_zero, add_zero]
  · simp only [hA_add_right_lemma_2, hA_sum_right_lemma_3, hA_smul_right_lemma, hpe, hpf, hpz, mul_zero, Finset.sum_const_zero,
      add_zero]
theorem hA_span_left (s w : VA X.B.I)
    (hs : s ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X)))
    (hw : ∀ a, hA X.B.I (eA X a) w = 0) : hA X.B.I s w = 0 := by
  first
  | (induction hs using Submodule.span_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hw a
      | zero => exact hA_zero_left X w
      | add x y _ _ hx hy => rw [hA_add_left_lemma_4, hx, hy, add_zero]
      | smul c x _ hx => exact hA_smul_left_zero_lemma_6 X c x w hx)
  | (refine Submodule.span_induction hs ?_ ?_ ?_ ?_
      · rintro x ⟨a, rfl⟩
        exact hw a
      · exact hA_zero_left X w
      · intro x y hx hy
        rw [hA_add_left_lemma_4, hx, hy, add_zero]
      · intro c x hx
        exact hA_smul_left_zero_lemma_6 X c x w hx)
theorem hA_span_right (x s : VA X.B.I)
    (hs : s ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X)))
    (hx : ∀ a, hA X.B.I x (eA X a) = 0) : hA X.B.I x s = 0 := by
  first
  | (induction hs using Submodule.span_induction with
      | mem y hy => obtain ⟨a, rfl⟩ := hy; exact hx a
      | zero => exact hA_zero_right_lemma_7 X x
      | add y z _ _ hy hz => rw [hA_add_right_lemma_2, hy, hz, add_zero]
      | smul c y _ hy => rw [hA_smul_right_lemma, hy, mul_zero])
  | (refine Submodule.span_induction hs ?_ ?_ ?_ ?_
      · rintro y ⟨a, rfl⟩
        exact hx a
      · exact hA_zero_right_lemma_7 X x
      · intro y z hy hz
        rw [hA_add_right_lemma_2, hy, hz, add_zero]
      · intro c y hy
        rw [hA_smul_right_lemma, hy, mul_zero])
theorem e_mem_span (a : Fin D.R.rS) :
    eA X a ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X)) := by
  exact Submodule.subset_span ⟨a, rfl⟩
theorem hA_sub_PW_self (y y' : VA X.B.I) :
    hA X.B.I y y' = hA X.B.I (PWl X u y) (PWl X u y') + hA X.B.I (y - PWl X u y) (y' - PWl X u y') := by
  have h1 := (hA_perp_sub X u (PWl X u y) y' (fun a => hA_e_PW X u a y) (fun a => hA_f_PW X u a y)
    (hA_z_PW X u y)).2
  have h2 := (hA_perp_sub X u (PWl X u y') y (fun a => hA_e_PW X u a y') (fun a => hA_f_PW X u a y')
    (hA_z_PW X u y')).1
  have hy : y = PWl X u y + (y - PWl X u y) := by abel
  have hy' : y' = PWl X u y' + (y' - PWl X u y') := by abel
  conv_lhs => rw [hy, hy']
  simp only [hA_add_left_lemma_4, hA_add_right_lemma_2, h1, h2, add_zero, zero_add]
theorem unit_of_formA (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F))
    (hM : ∀ x y, hA X.B.I (M *ᵥ x) (M *ᵥ y) = hA X.B.I x y) :
    Formalism.UG.cT (sigA X.B.I) M * X.B.I.J.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) * M =
      X.B.I.J.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) := by
  have hf : ∀ a b : VA X.B.I, hA X.B.I a b = (fun i => (sigA X.B.I) (a i)) ⬝ᵥ (X.B.I.J.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) *ᵥ b) := by
    intro a b
    simp only [hA, Formalism.UG.hform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] <;> rfl
  ext k l
  have h1 := hM (Pi.single k (1 : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Pi.single l (1 : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)
  rw [hf, hf] at h1
  have hσ : (fun i => (sigA X.B.I) ((M *ᵥ (Pi.single k (1 : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) i)) =
      (M.map (sigA X.B.I)) *ᵥ (fun i => (sigA X.B.I) ((Pi.single k (1 : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) i)) := by
    funext i
    exact RingHom.map_mulVec _ _ _ _
  rw [hσ, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show (M.map (sigA X.B.I))ᵀ = Formalism.UG.cT (sigA X.B.I) M from rfl] at h1
  have hs : (fun i => (sigA X.B.I) ((Pi.single k (1 : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) i)) =
      (Pi.single k (1 : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Pi.single_apply, hi]
  rw [hs] at h1
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
end Form
section Levi
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
structure SA (G G' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) : Prop where
  unit : Formalism.UG.cT (sigA X.B.I) G * X.B.I.J.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) * G =
    X.B.I.J.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F))
  inv1 : G' * G = 1
  inv2 : G * G' = 1
  c1 : C1 (eA X) G
  c2 : (G - 1) *ᵥ zA X u ∈ SpL (eA X) D.R.rS
variable {G G' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)}
theorem SA.hA_G (h : SA (u := u) G G') (x y : VA X.B.I) : hA X.B.I (G *ᵥ x) (G *ᵥ y) = hA X.B.I x y := by
  have hf : ∀ a b : VA X.B.I, hA X.B.I a b = (fun i => (sigA X.B.I) (a i)) ⬝ᵥ (X.B.I.J.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) *ᵥ b) := by
    intro a b
    simp only [hA, Formalism.UG.hform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] <;> rfl
  rw [hf, hf]
  have hσ : (fun i => (sigA X.B.I) ((G *ᵥ x) i)) = (G.map (sigA X.B.I)) *ᵥ (fun i => (sigA X.B.I) (x i)) := by
    funext i
    exact RingHom.map_mulVec _ _ _ _
  rw [hσ, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show (G.map (sigA X.B.I))ᵀ = Formalism.UG.cT (sigA X.B.I) G from rfl, h.unit]
theorem SA.pres (h : SA (u := u) G G') (s : VA X.B.I)
    (hs : s ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X))) :
    G *ᵥ s ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X)) := by
  have hc1 : ∀ b, (G - 1) *ᵥ eA X b ∈ SpL (eA X) b.1 := h.c1
  have hmem : ∀ a, G *ᵥ eA X a ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X)) := by
    intro a
    have h2 : G *ᵥ eA X a = (G - 1) *ᵥ eA X a + eA X a := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    rw [h2]
    refine Submodule.add_mem _ ?_ (e_mem_span X a)
    exact Submodule.span_mono (Set.image_subset_range _ _) (hc1 a)
  have hle : Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X)) ≤ (Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X))).comap (Matrix.mulVecLin G) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact hmem a
  have h3 := hle hs
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at h3
theorem SA.inv_e (h : SA (u := u) G G') (a : Fin D.R.rS) :
    G' *ᵥ eA X a ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X)) := by
  have hc1 : ∀ b, (G - 1) *ᵥ eA X b ∈ SpL (eA X) b.1 := h.c1
  suffices H : ∀ k : ℕ, ∀ b : Fin D.R.rS, b.1 < k → G' *ᵥ eA X b ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X)) from
    H _ a (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro b hb; exact absurd hb (Nat.not_lt_zero _)
  | succ k ih =>
    intro b hb
    have key : G' *ᵥ eA X b = eA X b - G' *ᵥ ((G - 1) *ᵥ eA X b) := by
      rw [Matrix.mulVec_mulVec, mul_sub, h.inv1, mul_one, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
    rw [key]
    refine Submodule.sub_mem _ (e_mem_span X b) ?_
    have hle : SpL (eA X) b.1 ≤ (Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X))).comap (Matrix.mulVecLin G') := by
      unfold SpL
      rw [Submodule.span_le]
      rintro _ ⟨c, hc, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
      have hc' : c.1 < b.1 := hc
      exact ih c (lt_of_lt_of_le hc' (Nat.lt_succ_iff.mp hb))
    have h3 := hle (hc1 b)
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at h3
theorem SA.coordinate_inverse_zeta (h : SA (u := u) G G') :
    (G' - 1) *ᵥ zA X u ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X)) := by
  have hc2 : (G - 1) *ᵥ zA X u ∈ SpL (eA X) D.R.rS := h.c2
  have key : (G' - 1) *ᵥ zA X u = -(G' *ᵥ ((G - 1) *ᵥ zA X u)) := by
    rw [Matrix.mulVec_mulVec, mul_sub, h.inv1, mul_one, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  rw [key]
  refine Submodule.neg_mem _ ?_
  have hle : SpL (eA X) D.R.rS ≤ (Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X))).comap (Matrix.mulVecLin G') := by
    unfold SpL
    rw [Submodule.span_le]
    rintro _ ⟨b, _, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact h.inv_e b
  have h3 := hle hc2
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at h3
theorem SA.perp (h : SA (u := u) G G') (w : VA X.B.I) (he : ∀ a, hA X.B.I (eA X a) w = 0)
    (hz : hA X.B.I (zA X u) w = 0) :
    (∀ a, hA X.B.I (eA X a) (G *ᵥ w) = 0) ∧ hA X.B.I (zA X u) (G *ᵥ w) = 0 := by
  have hG : ∀ x y, hA X.B.I (G *ᵥ x) (G *ᵥ y) = hA X.B.I x y := h.hA_G
  have hGG : ∀ x, G *ᵥ (G' *ᵥ x) = x := fun x => by rw [Matrix.mulVec_mulVec, h.inv2, Matrix.one_mulVec]
  constructor
  · intro a
    rw [← hGG (eA X a), hG]
    exact hA_span_left X _ w (h.inv_e a) he
  · rw [← hGG (zA X u), hG]
    have e1 : G' *ᵥ zA X u = zA X u + (G' - 1) *ᵥ zA X u := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    rw [e1, hA_add_left_lemma_4, hz, hA_span_left X _ w h.coordinate_inverse_zeta he, add_zero]
theorem SA.sub_PW_mem (h : SA (u := u) G G') (w : VA X.B.I) (he : ∀ a, hA X.B.I (eA X a) w = 0)
    (hz : hA X.B.I (zA X u) w = 0) :
    G *ᵥ w - PWl X u (G *ᵥ w) ∈ Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (Set.range (eA X)) := by
  obtain ⟨hpe, hpz⟩ := h.perp w he hz
  rw [sub_PW]
  simp only [hpe, hpz, zero_smul, Finset.sum_const_zero, add_zero, mul_zero]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (e_mem_span X a)
variable (X u) in

def Hf (G : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) (y : VA X.B.I) : VA X.B.I :=
  PWl X u (G *ᵥ PWl X u y) + (y - PWl X u y)
variable (X u) in
def Hl (G : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) :
    VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] VA X.B.I where
  toFun := Hf X u G
  map_add' y y' := by
    simp only [Hf, map_add, mulVec_add]; abel
  map_smul' c y := by
    simp only [Hf, map_smul, mulVec_smul, RingHom.id_apply, smul_add, smul_sub]
variable (X u) in
def Hm (G : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) :
    Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) :=
  LinearMap.toMatrix' (Hl X u G)
theorem Hm_mulVec (y : VA X.B.I) : Hm X u G *ᵥ y = Hf X u G y := by
  first
  | (rw [Hm, LinearMap.toMatrix'_mulVec]; rfl)
  | simp [Hm, Hl, LinearMap.toMatrix'_mulVec]
theorem SA.hA_H (h : SA (u := u) G G') (x y : VA X.B.I) :
    hA X.B.I (Hm X u G *ᵥ x) (Hm X u G *ᵥ y) = hA X.B.I x y := by
  have hPH : ∀ z, PWl X u (Hm X u G *ᵥ z) = PWl X u (G *ᵥ PWl X u z) := by
    intro z
    rw [Hm_mulVec]
    simp only [Hf, map_add, PW_idem, PW_sub_self, add_zero]
  have hRH : ∀ z, Hm X u G *ᵥ z - PWl X u (Hm X u G *ᵥ z) = z - PWl X u z := by
    intro z
    rw [hPH, Hm_mulVec]
    simp only [Hf]
    abel
  have core : hA X.B.I (PWl X u (G *ᵥ PWl X u x)) (PWl X u (G *ᵥ PWl X u y)) = hA X.B.I (PWl X u x) (PWl X u y) := by
    have hs := h.sub_PW_mem (PWl X u x) (fun a => hA_e_PW X u a x) (hA_z_PW X u x)
    have hs' := h.sub_PW_mem (PWl X u y) (fun a => hA_e_PW X u a y) (hA_z_PW X u y)
    have z1 : hA X.B.I (PWl X u (G *ᵥ PWl X u x)) ((G *ᵥ PWl X u y) - PWl X u (G *ᵥ PWl X u y)) = 0 :=
      hA_span_right X _ _ hs' (fun a => hA_symm_zero X (hA_e_PW X u a (G *ᵥ PWl X u x)))
    have z2 : hA X.B.I ((G *ᵥ PWl X u x) - PWl X u (G *ᵥ PWl X u x)) (PWl X u (G *ᵥ PWl X u y)) = 0 :=
      hA_span_left X _ _ hs (fun a => hA_e_PW X u a (G *ᵥ PWl X u y))
    have z3 : hA X.B.I ((G *ᵥ PWl X u x) - PWl X u (G *ᵥ PWl X u x)) ((G *ᵥ PWl X u y) - PWl X u (G *ᵥ PWl X u y)) = 0 :=
      hA_span_left X _ _ hs (fun a => hA_span_right X (eA X a) _ hs' (fun b => hA_e_e X a b))
    have h0 := h.hA_G (PWl X u x) (PWl X u y)
    have ex : PWl X u (G *ᵥ PWl X u x) + ((G *ᵥ PWl X u x) - PWl X u (G *ᵥ PWl X u x)) = (G *ᵥ PWl X u x) := by abel
    have ey : PWl X u (G *ᵥ PWl X u y) + ((G *ᵥ PWl X u y) - PWl X u (G *ᵥ PWl X u y)) = (G *ᵥ PWl X u y) := by abel
    rw [← ex, ← ey] at h0
    simp only [hA_add_left_lemma_4, hA_add_right_lemma_2, z1, z2, z3, add_zero] at h0
    exact h0
  rw [hA_sub_PW_self X u (Hm X u G *ᵥ x) (Hm X u G *ᵥ y), hRH, hRH, hPH, hPH, core, ← hA_sub_PW_self X u x y]
theorem Hl_comp (h : SA (u := u) G G') (h' : SA (u := u) G' G) : (Hl X u G).comp (Hl X u G') = LinearMap.id := by
  refine LinearMap.ext fun y => ?_
  show Hf X u G (Hf X u G' y) = y
  have hp1 : PWl X u (Hf X u G' y) = PWl X u (G' *ᵥ PWl X u y) := by
    simp only [Hf, map_add, PW_idem, PW_sub_self, add_zero]
  have hp2 : Hf X u G' y - PWl X u (Hf X u G' y) = y - PWl X u y := by
    rw [hp1]
    simp only [Hf]
    abel
  have hs := h'.sub_PW_mem (PWl X u y) (fun a => hA_e_PW X u a y) (hA_z_PW X u y)
  have hGs := h.pres _ hs
  have key : PWl X u (G *ᵥ PWl X u (G' *ᵥ PWl X u y)) = PWl X u y := by
    have e1 : PWl X u (G' *ᵥ PWl X u y) =
        G' *ᵥ PWl X u y - (G' *ᵥ PWl X u y - PWl X u (G' *ᵥ PWl X u y)) := by abel
    rw [e1, Matrix.mulVec_sub, map_sub, PW_span X u _ hGs, sub_zero, Matrix.mulVec_mulVec, h.inv2,
      Matrix.one_mulVec, PW_idem]
  show PWl X u (G *ᵥ PWl X u (Hf X u G' y)) + (Hf X u G' y - PWl X u (Hf X u G' y)) = y
  rw [hp2, hp1, key]
  abel
theorem Hm_mul (h : SA (u := u) G G') (h' : SA (u := u) G' G) : Hm X u G * Hm X u G' = 1 := by
  rw [Hm, Hm, ← LinearMap.toMatrix'_comp, Hl_comp h h', LinearMap.toMatrix'_id]
def HGL (h : SA (u := u) G G') (h' : SA (u := u) G' G) : GL (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) :=
  ⟨Hm X u G, Hm X u G', Hm_mul h h', Hm_mul h' h⟩
theorem HGL_unit (h : SA (u := u) G G') (h' : SA (u := u) G' G) :
    HGL h h' ∈ Formalism.UG.UPts X.B.I.cm.sig X.B.I.J (Af X.B.I.F) := by
  first
  | exact unit_of_formA X (Hm X u G) (h.hA_H)
  | (simp only [Formalism.UG.UPts, Set.mem_setOf_eq, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk]
     exact unit_of_formA X (Hm X u G) (h.hA_H))
  | (show Formalism.UG.cT (sigA X.B.I) (Hm X u G) * X.B.I.J.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) * Hm X u G =
       X.B.I.J.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F))
     exact unit_of_formA X (Hm X u G) (h.hA_H))
def HGf (h : SA (u := u) G G') (h' : SA (u := u) G' G) : X.B.I.Gf := ⟨HGL h h', HGL_unit h h'⟩
end Levi
section Final
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Final
end Formalism.L2.SG.Pf.FinLeviPf


