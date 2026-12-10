-- Prove2me | Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T10:56:55.099197+00:00
-- url     : https://prove2.me/theorems/318de4e3-21b5-516e-9999-02186a6a140f
-- title:
--   Exists Mid Lev Iff
-- statement:
--   Definitions and structural lemmas for Exists Mid Lev Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsMidLevIff.lean

import Mathlib
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_36.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KerMtPin
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemMoveLevUloc
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e8.hex_b3.Thm_Formalism_L2_Col_T_eq
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_4e.hex_6e.Thm_Formalism_L2_G_Cmp_yK_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_7c.hex_01.Thm_Formalism_MainNotions_G_CmpJ_scaleE_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_60.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_finiteAdele_baseChange_equiv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_57.hex_41.Thm_GlobalTheory_TwU_KapLawLt_congr
import Theorems.hex_4d.hex_51.Thm_GlobalTheory_TwU_KapLawLt_stab
import Theorems.hex_94.hex_a8.Thm_GlobalTheory_TwU_chi_toMoved
import Theorems.hex_bb.hex_16.Thm_GlobalTheory_TwU_latAd_basePt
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
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] Formalism.L2.G.Cmp.yK_apply
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
attribute [local simp] Formalism.MainNotions.G.CmpJ.scaleE_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
namespace GlobalTheory.TwU
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct
section Cong
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
def CongAt (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (k : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : Prop :=
  ∀ a b, IntAtA (F := F) P (iA F E (((qOf P : ℕ) : E) ^ n)⁻¹ *
    ((k : Matrix (Fin N) (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) - 1) a b)
abbrev ratA (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [Algebra F E] {N : ℕ} :
    GL (Fin N) E →* GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F) :=
  bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F))
def NearAt (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (g : GL (Fin N) E) : Prop :=
  CongAt P n (x⁻¹ * ratA F g)
theorem congAt_one (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) : CongAt (F := F) (N := N) P n 1 := by
  intro a b
  refine ⟨1, fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  simp
end Cong
section Lat
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {N : ℕ}
def latCo (sp : Spaces R F E) (J : Matrix (Fin N) (Fin N) E) (co : GL (Fin N) E) (a : 𝓞 E)
    (y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Lb : Submodule (𝓞 E) (Fin N → E)) : Submodule (𝓞 E) (Fin N → E) :=
  mvL co (compan (sp := sp) J a (latAd y Lb))
variable {sp : Spaces R F E}
def toStdCo (σ : E →+* E) (J : Matrix (Fin N) (Fin N) E) (co : GL (Fin N) E) : (Fin N → E) ≃ₗ[E] (Fin N → E) :=
  (toLE co).symm.trans (stdCo σ J)
end Lat
section SeamS
open Formalism.L2.Ker Formalism.MainNotions
variable {D : D7} {X : Fields} (s : Seam D X)
def seamP (P : HeightOneSpectrum (𝓞 X.E)) : HeightOneSpectrum (𝓞 D.host.E) :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE) P
def seamGL {n : ℕ} : (Sp X.E n ≃ₗ[X.E] Sp X.E n) →* GL (Fin n) D.host.E :=
  (bc (s.iE : X.E →+* D.host.E)).comp
    ((Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := X.E)).symm.toMonoidHom.comp
      (LinearMap.GeneralLinearGroup.generalLinearEquiv X.E (Fin n → X.E)).symm.toMonoidHom)
def seamHom {a b : ℕ} (x : HomE D.host.E a b) : HomE X.E a b :=
  Matrix.toLin' ((LinearMap.toMatrix' x).map s.iE.symm)
end SeamS
section Levels
open Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
def MidLev (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) (g : Sp X.E (R.N j) ≃ₗ[X.E] Sp X.E (R.N j)) (z : X.K) : Prop :=
  ∃ r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j P.1) h,
    (∀ x, r (Loc.inX X.E (R.N j) (cOf R j) x) = Loc.inX X.E (R.N j) (cOf R j) (g x)) ∧ z = chiInv Ch sel mu cst j P h r
theorem exists_midLev_iff (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) (g : Sp X.E (R.N j) ≃ₗ[X.E] Sp X.E (R.N j)) :
    (∃ z, MidLev Ch sel mu cst j P h g z) ↔ g ∈ prCat (Pr := Pr) cst.sharp j P.1 h :=
  ⟨fun ⟨_, r, hr, hg, _⟩ => ⟨r, hr, hg⟩, fun ⟨r, hr, hg⟩ => ⟨_, r, hr, hg, rfl⟩⟩
open Classical in

def SameCoset {n : ℕ} (P : rowSG Pr sel mu) (y y' : Sp X.E n) : Prop :=
  ∀ l, IntAt P.1 (((qOf P.1 : X.E) ^ (if P.1 ∈ Pr.vGs then 0 else cst.M))⁻¹ * (y - y') l)
open Classical in

def topDep (P : rowSG Pr sel mu) : ℕ := if P.1 ∈ Pr.vGs then 1 else 2 * cst.M
open Classical in

def rowLevTop (Pr : Primes X) (R : Ranks) (sharp : Bool) (n : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) :
    Subgroup (Sp X.E ((n - 1) + 0) ≃ₗ[X.E] Sp X.E ((n - 1) + 0)) :=
  if P ∈ Pr.vGs then
    (if sharp then LocE.JGsym P (qOf P) R.k R.rS R.r R.t (n - 1) 0 else LocE.JG P (qOf P) R.k R.r R.t (n - 1) 0)
  else LocE.JQ P (qOf P) R.r (n - 1) 0
open Classical in

def rowChrTop (sharp : Bool) (j n : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) (h : HomE X.E ((n - 1) + 0) ((n - 1) + 0)) : X.K :=
  if P ∈ Pr.vGs then
    (if sharp then LocE.lamGBS (qOf P) (psi0P Ch P) (chiP Ch P) R.k R.r R.t j (n - 1) 0 h
      else LocE.lamGB (qOf P) (psi0P Ch P) (chiP Ch P) R.k R.r R.t j (n - 1) 0 h)
  else LocE.lamQB (resChar (mu : Chr X.F X.E X.K) P) R.r (n - 1) h
def TopLev (j : ℕ) (P : rowSG Pr sel mu) (g : Sp X.E (R.N j) ≃ₗ[X.E] Sp X.E (R.N j)) (z : X.K) : Prop :=
  ∃ g' ∈ rowLevTop Pr R cst.sharp (R.N j) P.1,
    prXpG X.E (R.N j) ∘ₗ g.toLinearMap = g'.toLinearMap ∘ₗ prXpG X.E (R.N j) ∧
    atNL X.E (R.N j) (R.N j - 1) ∘ₗ g.toLinearMap = atNL X.E (R.N j) (R.N j - 1) ∧
    z = rowChrTop Ch mu cst.sharp j (R.N j) P.1 g'.toLinearMap
example (j : ℕ) (P : rowSG Pr sel mu) : ∃ z, TopLev Ch sel mu cst j P 1 z :=
  ⟨_, 1, Subgroup.one_mem _, rfl, rfl, rfl⟩
example (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) : ∃ z, MidLev Ch sel mu cst j P h 1 z :=
  (exists_midLev_iff Ch sel mu cst j P h 1).2 (Subgroup.one_mem _)
end Levels
section Moved
open Formalism.L2.Forms
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {S : StepLevel F E σ J T f bad} (k : basePts S) (κ : S.U)
theorem mul_toMoved {x x₁ : UPts σ J (FiniteAdeleRing (𝓞 F) F)} (e : x₁.1 = x.1 * κ.1) :
    (x₁ * basePtU k).1 = (x * basePtU k).1 * (toMoved k κ).1 := by
  show x₁.1 * k.1 = x.1 * k.1 * (k.1⁻¹ * κ.1 * k.1)
  rw [e]
  group
theorem det_toMoved : Matrix.GeneralLinearGroup.det (toMoved k κ).1 = Matrix.GeneralLinearGroup.det κ.1 := by
  show Matrix.GeneralLinearGroup.det (k.1⁻¹ * κ.1 * k.1) = _
  rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
theorem prV_mul_basePt {x x₁ : UPts σ J (FiniteAdeleRing (𝓞 F) F)} (v : HeightOneSpectrum (𝓞 F))
    (e : bc (prV (E := E) v) x₁.1 = bc (prV (E := E) v) x.1) :
    bc (prV (E := E) v) (x₁ * basePtU k).1 = bc (prV (E := E) v) (x * basePtU k).1 := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, e]
end Moved
section Charts
open Formalism.L2.Forms Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 1000000 in

structure StepCharts (C : ColumnChain D.R D.what₂.Tau (D.hcW u)) (i : ℕ) (hi : i ≤ D.R.m) where

  T : ℕ

  bad : Set (HeightOneSpectrum (𝓞 D.host.F))

  eY : C.Y i ≃ Fr D i hi

  Ch : Type

  chOf : C.cls i → Ch

  lat : C.cls i → Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E)

  K : ∀ β : Ch, LevelChart D T bad i hi (fun c : {c // chOf c = β} => C.stab i c.1) (fun c => lat c.1)
namespace StepCharts
variable {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {i : ℕ} {hi : i ≤ D.R.m}
def ofStepIn {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
    {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {G : GAtP p}
    (S : StepIn M i hi G) : StepCharts C i hi where
  T := S.T
  bad := S.bad
  eY := S.eY
  Ch := S.Ch
  chOf := S.chOf
  lat := S.lat
  K := S.K
def ofOne {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))} (eY : C.Y i ≃ Fr D i hi)
    {lat : C.cls i → Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E)} (K : LevelChart D T bad i hi (C.stab i) lat) : StepCharts C i hi where
  T := T
  bad := bad
  eY := eY
  Ch := Unit
  chOf := fun _ => ()
  lat := lat
  K := fun _ =>
    { lev := K.lev
      y := fun c => K.y c.1
      y_bij := K.y_bij.comp ⟨Subtype.val_injective, fun c => ⟨⟨c, rfl⟩, rfl⟩⟩
      y_lat := fun c => K.y_lat c.1
      stabI := fun c => K.stabI c.1
      stabI_inj := fun c => K.stabI_inj c.1
      stabI_range := fun c => K.stabI_range c.1 }
variable (St : StepCharts C i hi)
def y (c : C.cls i) : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) := (St.K (St.chOf c)).y ⟨c, rfl⟩
abbrev Base : Type := ∀ β : St.Ch, basePts (St.K β).lev
def move (k : St.Base) : StepCharts C i hi := { St with K := fun β => moveChart (St.K β) (k β) }
end StepCharts
end Charts
section LevTie
open Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Fields} (s : Seam D X) {i : ℕ} {hi : i ≤ D.R.m} {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
  (lev : StepLevel D.host.F D.host.E (sigD D) (gramN D i hi) T D.R.f bad) {SB : Finset (HeightOneSpectrum (𝓞 X.E))}
  (fb : SB → GL (Fin (D.R.N i)) D.host.E) (dep : SB → ℕ)
  (Rel : SB → (Sp X.E (D.R.N i) ≃ₗ[X.E] Sp X.E (D.R.N i)) → X.K → Prop)
def InFrame (P : SB) (κ : GL (Fin (D.R.N i)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (g : Sp X.E (D.R.N i) ≃ₗ[X.E] Sp X.E (D.R.N i)) : Prop :=
  NearAt (seamP s P.1) (dep P) ((ratA D.host.F (fb P))⁻¹ * κ * ratA D.host.F (fb P)) (seamGL s g)
def LocLe : Prop :=
  ∀ (P : SB) (v : HeightOneSpectrum (𝓞 D.host.F)), IsOver v (seamP s P.1) →
    ∀ κ ∈ UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F), bc (prV (E := D.host.E) v) κ ∈ lev.Uloc v →
      ∃ g z, Rel P g z ∧ InFrame s fb dep P κ g
def LocGe : Prop :=
  ∀ (P : SB) (v : HeightOneSpectrum (𝓞 D.host.F)), IsOver v (seamP s P.1) →
    ∀ κ ∈ UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F),
      (∃ g z, Rel P g z ∧ InFrame s fb dep P κ g) → bc (prV (E := D.host.E) v) κ ∈ lev.Uloc v
def ChiIs : Prop :=
  ∀ (κ : lev.U) (g : SB → Sp X.E (D.R.N i) ≃ₗ[X.E] Sp X.E (D.R.N i)) (z : SB → X.K),
    (∀ P, Rel P (g P) (z P) ∧ InFrame s fb dep P κ.1 (g P)) → ((lev.chi κ : ℂˣ) : ℂ) * s.σ₀ (∏ P, z P) = 1
def FunMoved {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (P : ST) (v : HeightOneSpectrum (𝓞 D.host.F)) (h : (T : 𝓞 D.host.F) ∈ v.asIdeal)
    (ι : lev.fM v h →+ 𝓞 X.E ⧸ P.1.asIdeal) (x : GL (Fin (D.R.N i)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (d : Deco X.E (D.R.N i) ST SG) : Prop :=
  ∀ w ∈ d.N, ∀ z : latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v)
      (Submodule.span (𝓞 D.host.E) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) lev.Lb)),
    (z.1 = fun l => prV (E := D.host.E) v (pullV (F := D.host.F) x (fun a => s.iE (w a)) l)) → d.f P w = ι (lev.fT v h z)
example (P : SB) : InFrame s fb dep P 1 1 := by
  unfold InFrame NearAt
  simpa using congAt_one (F := D.host.F) (N := D.R.N i) (seamP s P.1) (dep P)
end LevTie
section Comparison₂
open Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def IsAdIso {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ι : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E) : Prop :=
  (∀ x : E, ι (x ⊗ₜ[F] 1) = algebraMap E _ x) ∧
    ∀ y, y ∈ RInt F E ↔ ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (ι y P) ≤ 1
theorem exists_isAdIso (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    ∃ ι : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E, IsAdIso ι := by
  obtain ⟨ι, h1, h2, -⟩ := GlobalTheory.AdeleBaseChange.exists_finiteAdele_baseChange_equiv F E
  exact ⟨ι, h1, h2⟩
theorem IsAdIso.val_le {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {ι : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E} (hι : IsAdIso ι) {P : HeightOneSpectrum (𝓞 E)} {z : AfE F E}
    (h : IntAtA (F := F) P z) : Valued.v (ι z P) ≤ 1 := by
  obtain ⟨s, hs, hm⟩ := h
  have h1 := (hι.2 _).1 hm P
  have h2 : ι (iA F E (algebraMap (𝓞 E) E s)) = algebraMap E _ (algebraMap (𝓞 E) E s) := hι.1 _
  rw [map_mul, h2] at h1
  have h3 : Valued.v ((algebraMap E (FiniteAdeleRing (𝓞 E) E) (algebraMap (𝓞 E) E s)) P) = 1 := by
    show Valued.v (((algebraMap (𝓞 E) E s : E)) : P.adicCompletion E) = 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem P).2 hs
  have h4 : (algebraMap E (FiniteAdeleRing (𝓞 E) E) (algebraMap (𝓞 E) E s) * ι z) P =
      (algebraMap E (FiniteAdeleRing (𝓞 E) E) (algebraMap (𝓞 E) E s)) P * ι z P := rfl
  rwa [h4, map_mul, h3, one_mul] at h1
example {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : HeightOneSpectrum (𝓞 E)) (n : ℕ)
    (h : CongAt (F := F) P n (-1 : GL (Fin 1) (AfE F E))) : P.valuation E ((((qOf P : ℕ) : E) ^ n)⁻¹ * (-2)) ≤ 1 := by
  obtain ⟨ι, hι⟩ := exists_isAdIso F E
  have h1 := hι.val_le (h 0 0)
  have h2 : iA F E (((qOf P : ℕ) : E) ^ n)⁻¹ * (((-1 : GL (Fin 1) (AfE F E)) : Matrix (Fin 1) (Fin 1) (AfE F E)) - 1) 0 0 =
      iA F E ((((qOf P : ℕ) : E) ^ n)⁻¹ * (-2)) := by
    rw [map_mul, map_neg, map_ofNat]
    congr 1
    simp
    norm_num
  rw [h2, show ι (iA F E ((((qOf P : ℕ) : E) ^ n)⁻¹ * (-2))) = algebraMap E _ ((((qOf P : ℕ) : E) ^ n)⁻¹ * (-2)) from hι.1 _] at h1
  rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact h1
section W
variable {D : D7} {X : Fields} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)}
  {Pr : Primes X} (Ch : Chars X Pr D.R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr D.R (QE sel (mu : Chr X.F X.E X.K)))
def IsChainTopW (r : KerRead C X) (σ : X.K →+* ℂ) (v : Pr.Word) (m2 : ℕ)
    (pt : ∀ i, i ≤ m2 + 1 → C.cls i → ChPt (R := D.R) sel mu v i) (ix : ∀ i, i ≤ m2 → C.cls i → L.β i)
    (yb : C.cls (m2 + 1) → Set (Sp X.E (D.R.N (m2 + 1)))) (pT : C.cls (m2 + 1 + 1) → ChPt (R := D.R) sel mu v (m2 + 1 + 1)) : Prop :=
  (∀ i (hi : i ≤ m2 + 1) c, r.N i c = (pt i hi c).deco.1.N) ∧
  (∀ c', yb c' ∈ ybSet sel mu cst (pt (m2 + 1) le_rfl c').deco.1.N) ∧
  (∀ i (hi : i < m2) c c' x, r.Xi i c c' x =
    σ (XiEntry Ch sel mu cst L i (ix i hi.le c) (ix (i + 1) hi c') (pt i (by omega) c) (pt (i + 1) (by omega) c') x)) ∧
  (∀ c c' x, r.Xi m2 c c' x =
    σ (XiCpl1 Ch sel mu cst L m2 (ix m2 le_rfl c) (pt m2 (Nat.le_succ _) c) (pt (m2 + 1) le_rfl c') (yb c') x)) ∧
  r.TopPinAt Ch sel mu cst σ v m2 (pt (m2 + 1) le_rfl) yb pT ∧
  (∀ i, i ≤ m2 + 1 → ∀ c, r.pin i c) ∧ ∀ c', r.pin (m2 + 1 + 1) c' ↔ ∃ d, OverRow sel mu v d (pT c')
end W
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} (t : KerEntTied ex) (u : D.what₂.Word) (μ : D.what₂.Tup)
include μ in

theorem m_eq : D.R.m = t.m2 + 2 := (t.idx_ok μ).hm
include μ in

theorem cpl_lt : t.m2 + 1 < D.R.m := by have := m_eq t μ; omega
include μ in

theorem top_le : t.m2 + 1 + 1 ≤ D.R.m := by have := m_eq t μ; omega
abbrev SB : Finset (HeightOneSpectrum (𝓞 t.X.E)) := rowSG t.Pr t.sel (t.tup μ)
def UnderSB (v : HeightOneSpectrum (𝓞 D.host.F)) : Prop := ∃ P ∈ SB t μ, IsOver v (seamP t.seam P)
def ssRec : Finset (HeightOneSpectrum (𝓞 D.host.E)) :=
  (t.rd u μ).SS.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv t.seam.iE)).toEmbedding
abbrev ChainCharts (D : D7) (u : D.what₂.Word) (μ : D.what₂.Tup) : Type 1 := ∀ i (hi : i ≤ D.R.m), StepCharts (D.chTw u μ) i hi
variable (St : ChainCharts D u μ)
structure AdData where

  crd : ∀ i, i ≤ D.R.m → GL (Fin (D.R.N i)) D.host.E

  iA : AfE t.X.F t.X.E ≃+* AfE D.host.F D.host.E

  q : (AfE t.X.F t.X.E)ˣ →* D.Dt

  pt : ∀ i, i ≤ D.R.m → (D.chTw u μ).cls i → ChPt (R := D.R) t.sel (t.tup μ) (t.word u) i

  yb : (D.chTw u μ).cls (t.m2 + 1) → Set (Sp t.X.E (D.R.N (t.m2 + 1)))

  ib : ∀ i (hi : i < D.R.m), (St i hi.le).Ch → (t.idx μ).β i

  fb : ∀ i (hi : i ≤ D.R.m), (St i hi).Ch → SB t μ → GL (Fin (D.R.N i)) D.host.E

  y0 : (St (t.m2 + 1) (cpl_lt t μ).le).Ch → SB t μ → Sp t.X.E (D.R.N (t.m2 + 1))
variable {t u μ St} (A : AdData t u μ St) (dtU : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm →* D.Dt) (a : 𝓞 D.host.E)
def AdData.midRel (i : ℕ) (hi : i < D.R.m) (β : (St i hi.le).Ch) (P : SB t μ)
    (g : Sp t.X.E (D.R.N i) ≃ₗ[t.X.E] Sp t.X.E (D.R.N i)) (z : t.X.K) : Prop :=
  MidLev t.Ch t.sel (t.tup μ) (t.cst μ) i P ((t.idx μ).h i (A.ib i hi β) P) g z
def AdData.cplRel (β : (St (t.m2 + 1) (cpl_lt t μ).le).Ch) (P : SB t μ)
    (g : Sp t.X.E (D.R.N (t.m2 + 1)) ≃ₗ[t.X.E] Sp t.X.E (D.R.N (t.m2 + 1))) (z : t.X.K) : Prop :=
  A.midRel (t.m2 + 1) (cpl_lt t μ) β P g z ∧ SameCoset t.sel (t.tup μ) (t.cst μ) P (g (A.y0 β P)) (A.y0 β P)
def AdData.mov (i : ℕ) (hi : i ≤ D.R.m) (c : (D.chTw u μ).cls i) :
    GL (Fin (D.R.N i)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F) :=
  ratA D.host.F (A.crd i hi) * ((St i hi).y c).1
structure AdPins : Prop where

  fields : t.X.AbelianUnramifiedExtensionConditions

  sel : IsSel t.X t.sel

  avoid : (∀ k, t.Pr.g k ∈ t.S) ∧ t.Pr.T (t.word u) ∈ t.S

  ch : t.ChTie

  mu0 : ∀ j, Formalism.L2.Col.IsMu0 t.Ch t.seam.σ₀ (fun τ => (D.hc (t.seam.iT τ)).e j) j (t.glob.mu0 j)

  psi : ∀ P x, IsIntegral ℤ ((t.cst μ).psi P x)

  iA_rat : ∀ x : t.X.E, A.iA (x ⊗ₜ[t.X.F] 1) = t.seam.iE x ⊗ₜ[D.host.F] 1

  iA_int : ∀ y, A.iA y ∈ RInt D.host.F D.host.E ↔ y ∈ RInt t.X.F t.X.E

  q_read : t.IsUnitNormOneQuotient A.q

  q_dt : ∀ (x : (AfE t.X.F t.X.E)ˣ) (y : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm),
    Matrix.GeneralLinearGroup.det y.1 = h90 (sigD D) (Units.map A.iA.toRingHom.toMonoidHom x) → A.q x = dtU y

  muTil : ∀ ι : AfE t.X.F t.X.E ≃+* FiniteAdeleRing (𝓞 t.X.E) t.X.E, IsAdIso ι →
    ∀ (j : Fin D.R.m) (b : Neutral.B1.Ideles t.X.E) (x : (AfE t.X.F t.X.E)ˣ), Formalism.L2.Host.IsFinIdele b →
      ι (x : AfE t.X.F t.X.E) = (b : AdeleRing (𝓞 t.X.E) t.X.E).2 → D.muTil (j.1 + 1) (A.q x) = (t.glob.mu0 j).1 b

  ref : μ = D.what₂.mu0 → t.tup μ = 1 ∧ (t.O u μ).mt = D.muTil

  tw : t.MtTwAt A.q (· = μ)

  crd_orth : ∀ i (hi : i ≤ D.R.m), cT (sigD D : D.host.E →+* D.host.E) (A.crd i hi).1 * (A.crd i hi).1 = gramN D i hi

  frm : ∀ i (hi : i ≤ D.R.m) y τ, (t.O u μ).frm i y τ = atInf (embT D) (A.crd i hi).1 τ * ((St i hi).eY y).1 τ
structure AdTie : Prop where

  chain : IsChainTopW t.Ch t.sel (t.tup μ) (t.cst μ) (t.idx μ) (t.rd u μ) t.seam.σ₀ (t.word u) t.m2
    (fun i hi => A.pt i (hi.trans (cpl_lt t μ).le))
    (fun i hi c => A.ib i ((Nat.lt_succ_of_le hi).trans (cpl_lt t μ)) ((St i _).chOf c)) A.yb (A.pt _ (top_le t μ))

  T_eq : ∀ i hi, (St i hi).T = (D.mem u).A.T

  bad : ∀ i hi, ∀ v ∈ (St i hi).bad, UnderSB t μ v

  lat : ∀ i hi c, t.seam.lat ((t.rd u μ).N i c) =
    latCo D.sp (gramN D i hi) (A.crd i hi) a ((St i hi).y c).1 ((St i hi).K ((St i hi).chOf c)).lev.Lb

  frame : ∀ i hi c (P : SB t μ), NearAt (seamP t.seam P.1) ((t.cst μ).D P)
    (A.mov i hi c * ratA D.host.F (A.fb i hi ((St i hi).chOf c) P)) (seamGL t.seam (frsF t.sel (t.tup μ) (A.pt i hi c) P))

  fnl : ∀ i hi (β : (St i hi).Ch) (P : t.Pr.vT (t.word u)) (v : HeightOneSpectrum (𝓞 D.host.F)) (h : (((St i hi).T : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal),
    IsOver v (seamP t.seam P.1) → ∃ ι : ((St i hi).K β).lev.fM v h →+ 𝓞 t.X.E ⧸ P.1.asIdeal,
      ∀ c, (St i hi).chOf c = β → FunMoved t.seam ((St i hi).K β).lev P v h ι (A.mov i hi c) (A.pt i hi c).deco.1

  coset : ∀ c, ∀ y ∈ A.yb c, ∀ P : SB t μ, SameCoset t.sel (t.tup μ) (t.cst μ) P
    ((frsF t.sel (t.tup μ) (A.pt _ (cpl_lt t μ).le c) P).symm y) (A.y0 ((St _ (cpl_lt t μ).le).chOf c) P)

  levMid : ∀ i (hi : i < D.R.m), i ≤ t.m2 → ∀ β,
    LocLe t.seam ((St i hi.le).K β).lev (A.fb i hi.le β) (t.cst μ).D (A.midRel i hi β) ∧
    LocGe t.seam ((St i hi.le).K β).lev (A.fb i hi.le β) (t.cst μ).D (A.midRel i hi β) ∧
    ChiIs t.seam ((St i hi.le).K β).lev (A.fb i hi.le β) (t.cst μ).D (A.midRel i hi β)

  levCpl : ∀ β,
    LocLe t.seam ((St _ (cpl_lt t μ).le).K β).lev (A.fb _ _ β) (t.cst μ).D (A.cplRel β) ∧
    LocGe t.seam ((St _ (cpl_lt t μ).le).K β).lev (A.fb _ _ β) (t.cst μ).D (A.cplRel β) ∧
    ChiIs t.seam ((St _ (cpl_lt t μ).le).K β).lev (A.fb _ _ β) (t.cst μ).D (A.cplRel β)

  levTop : ∀ β,
    LocLe t.seam ((St _ (top_le t μ)).K β).lev (A.fb _ _ β) (topDep t.sel (t.tup μ) (t.cst μ))
      (TopLev t.Ch t.sel (t.tup μ) (t.cst μ) (t.m2 + 1 + 1)) ∧
    ChiIs t.seam ((St _ (top_le t μ)).K β).lev (A.fb _ _ β) (topDep t.sel (t.tup μ) (t.cst μ))
      (TopLev t.Ch t.sel (t.tup μ) (t.cst μ) (t.m2 + 1 + 1))

  dt : ∀ i hi c (y : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm),
    Matrix.GeneralLinearGroup.det y.1 = Matrix.GeneralLinearGroup.det ((St i hi).y c).1 → (t.O u μ).dt i c = dtU y

  aa : t.amb.AAUnit (Sall t.sel (t.tup μ) (t.word u))
variable {A dtU a}
variable (St) in

abbrev AdDatum : Type :=
  ∀ i (hi : i + 1 ≤ D.R.m), (St i (Nat.le_of_succ_le hi)).Ch → (St (i + 1) hi).Ch →
    UPts (sigD D) (gramN D i (Nat.le_of_succ_le hi)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) →
    UPts (sigD D) (gramN D (i + 1) hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) → HomE D.host.E (D.R.N i) (D.R.N (i + 1)) → ℂ
variable (A dtU a)
structure AdLawAt (XiAd : AdDatum St) (muT : ℕ → (AfE D.host.F D.host.E)ˣ → ℂ) : Prop where

  read : ∀ i hi c c' z, XiAd i hi ((St i _).chOf c) ((St (i + 1) hi).chOf c') ((St i _).y c) ((St (i + 1) hi).y c') z =
    (t.rd u μ).Xi i c c' (seamHom t.seam (inFr
      (toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)) (A.crd i (Nat.le_of_succ_le hi)))
      (toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D (i + 1) hi) (A.crd (i + 1) hi)) z))

  rat : ∀ i hi β β' x x' x₁ x₁', ∀ γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)),
    ∀ γ' ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D (i + 1) hi), x₁.1 = ratA D.host.F γ * x.1 → x₁'.1 = ratA D.host.F γ' * x'.1 →
    ∀ z, XiAd i hi β β' x₁ x₁' z = XiAd i hi β β' x x' (inFr
      (stdG (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)) γ)
      (stdG (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D (i + 1) hi) γ') z)

  lev : ∀ i hi β β' x x' x₁ x₁' (κ : ((St i (Nat.le_of_succ_le hi)).K β).lev.U) (κ' : ((St (i + 1) hi).K β').lev.U),
    x₁.1 = x.1 * κ.1 → x₁'.1 = x'.1 * κ'.1 → ∀ z,
    muT (i + 1) (Matrix.GeneralLinearGroup.det κ'.1) * ((((St i _).K β).lev.chi κ : ℂˣ) : ℂ) * XiAd i hi β β' x₁ x₁' z =
      muT (i + 1) (Matrix.GeneralLinearGroup.det κ.1) * ((((St (i + 1) hi).K β').lev.chi κ' : ℂˣ) : ℂ) * XiAd i hi β β' x x' z

  away : ∀ i hi β β' x x' x₁ x₁',
    (∀ v ∈ plUnder D.host.F (ssRec t u μ), bc (prV (E := D.host.E) v) x₁.1 = bc (prV (E := D.host.E) v) x.1 ∧
      bc (prV (E := D.host.E) v) x₁'.1 = bc (prV (E := D.host.E) v) x'.1) → XiAd i hi β β' x₁ x₁' = XiAd i hi β β' x x'

  loc : ∀ i hi β β' x x', DatLoc D t.cc (ssRec t u μ) (t.rd u μ).lev
    (latK D.sp (gramN D i (Nat.le_of_succ_le hi)) a x.1 ((St i _).K β).lev.Lb)
    (latK D.sp (gramN D (i + 1) hi) a x'.1 ((St (i + 1) hi).K β').lev.Lb) (XiAd i hi β β' x x')

  supp : ∀ i hi β β' x x' z, XiAd i hi β β' x x' z ≠ 0 → z ∈ divLat (t.rd u μ).lev (homAt (ssRec t u μ)
    (latK D.sp (gramN D i (Nat.le_of_succ_le hi)) a x.1 ((St i _).K β).lev.Lb)
    (latK D.sp (gramN D (i + 1) hi) a x'.1 ((St (i + 1) hi).K β').lev.Lb))

  int : ∀ i hi β β' x x' z, IntOff (t.O u μ).S (XiAd i hi β β' x x' z)

  mu_read : ∀ i < D.R.m, ∀ y : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm,
    muT (i + 1) (Matrix.GeneralLinearGroup.det y.1) = (((t.O u μ).mt (i + 1) (dtU y) : ℂˣ) : ℂ)

  mu_cls : ∀ i < D.R.m, ∀ k hk c, muT (i + 1) (Matrix.GeneralLinearGroup.det ((St k hk).y c).1) =
    (((t.O u μ).mt (i + 1) ((t.O u μ).dt k c) : ℂˣ) : ℂ)

  mu_mul : ∀ i < D.R.m, muT (i + 1) 1 = 1 ∧ ∀ x ∈ U1 (sigD D), ∀ y ∈ U1 (sigD D), muT (i + 1) (x * y) = muT (i + 1) x * muT (i + 1) y

  mu_alg : ∀ i < D.R.m, ∀ x ∈ U1 (sigD D), muT (i + 1) x ∈ TaylorLogMetric.Qbar

  mu_unr : ∀ i < D.R.m, ∀ x ∈ U1 (sigD D), x ∈ intU D.host.F D.host.E →
    (∀ v, UnderSB t μ v → prV (E := D.host.E) v (x : AfE D.host.F D.host.E) = 1) → muT (i + 1) x = 1

  mu_rat : ∀ i (hi : i < D.R.m), ∃ e : D.what₂.Tau → ℤ, (∀ τ, ((e τ : ℤ) : ℚ) = (D.hc τ).e ⟨i, hi⟩) ∧
    ∀ z : D.host.Eˣ, (z : D.host.E) * D.host.conj (z : D.host.E) = 1 →
      muT (i + 1) (ratId D.host.F D.host.E z) = ∏ τ, TaylorLogMetric.embT D τ (z : D.host.E) ^ e τ
def AdLaw : Prop := ∃ XiAd muT, AdLawAt A dtU a XiAd muT
variable {A dtU a}
variable (St) in

abbrev ChainBase : Type := ∀ i hi, (St i hi).Base
variable (St) in

def moveCharts (k : ChainBase St) : ChainCharts D u μ := fun i hi => (St i hi).move (k i hi)
def AdData.unmove {k : ChainBase St} (B : AdData t u μ (moveCharts St k)) : AdData t u μ St :=
  ⟨B.crd, B.iA, B.q, B.pt, B.yb, B.ib, B.fb, B.y0⟩
def AdDatum.unmove {k : ChainBase St} (Xi : AdDatum (moveCharts St k)) : AdDatum St := fun i hi β β' x x' =>
  Xi i hi β β' (x * basePtU (k i _ β)) (x' * basePtU (k (i + 1) hi β'))
variable (A dtU a)
structure AdLawAtB (k : ChainBase St) (XiAd : AdDatum St) (muT : ℕ → (AfE D.host.F D.host.E)ˣ → ℂ) : Prop where

  read : ∀ i hi c c' z, XiAd i hi ((St i _).chOf c) ((St (i + 1) hi).chOf c') ((St i _).y c) ((St (i + 1) hi).y c') z =
    (t.rd u μ).Xi i c c' (seamHom t.seam (inFr
      (toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)) (A.crd i (Nat.le_of_succ_le hi)))
      (toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D (i + 1) hi) (A.crd (i + 1) hi)) z))

  rat : ∀ i hi β β' x x' x₁ x₁', ∀ γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)),
    ∀ γ' ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D (i + 1) hi), x₁.1 = ratA D.host.F γ * x.1 → x₁'.1 = ratA D.host.F γ' * x'.1 →
    ∀ z, XiAd i hi β β' x₁ x₁' z = XiAd i hi β β' x x' (inFr
      (stdG (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)) γ)
      (stdG (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D (i + 1) hi) γ') z)

  lev : ∀ i hi β β' x x' x₁ x₁' (κ : ((St i (Nat.le_of_succ_le hi)).K β).lev.U) (κ' : ((St (i + 1) hi).K β').lev.U),
    x₁.1 = x.1 * κ.1 → x₁'.1 = x'.1 * κ'.1 → ∀ z,
    muT (i + 1) (Matrix.GeneralLinearGroup.det κ'.1) * ((((St i _).K β).lev.chi κ : ℂˣ) : ℂ) * XiAd i hi β β' x₁ x₁' z =
      muT (i + 1) (Matrix.GeneralLinearGroup.det κ.1) * ((((St (i + 1) hi).K β').lev.chi κ' : ℂˣ) : ℂ) * XiAd i hi β β' x x' z

  away : ∀ i hi β β' x x' x₁ x₁',
    (∀ v ∈ plUnder D.host.F (ssRec t u μ), bc (prV (E := D.host.E) v) x₁.1 = bc (prV (E := D.host.E) v) x.1 ∧
      bc (prV (E := D.host.E) v) x₁'.1 = bc (prV (E := D.host.E) v) x'.1) → XiAd i hi β β' x₁ x₁' = XiAd i hi β β' x x'

  loc : ∀ i hi β β' x x', DatLoc D t.cc (ssRec t u μ) (t.rd u μ).lev
    (latK D.sp (gramN D i (Nat.le_of_succ_le hi)) a x.1 ((St i _).K β).lev.Lb)
    (latK D.sp (gramN D (i + 1) hi) a x'.1 ((St (i + 1) hi).K β').lev.Lb) (XiAd i hi β β' x x')

  supp : ∀ i hi β β' x x' z, XiAd i hi β β' x x' z ≠ 0 → z ∈ divLat (t.rd u μ).lev (homAt (ssRec t u μ)
    (latK D.sp (gramN D i (Nat.le_of_succ_le hi)) a x.1 ((St i _).K β).lev.Lb)
    (latK D.sp (gramN D (i + 1) hi) a x'.1 ((St (i + 1) hi).K β').lev.Lb))

  int : ∀ i hi β β' x x' z, IntOff (t.O u μ).S (XiAd i hi β β' x x' z)

  mu_read : ∀ i < D.R.m, ∀ y : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm,
    muT (i + 1) (Matrix.GeneralLinearGroup.det y.1) = (((t.O u μ).mt (i + 1) (dtU y) : ℂˣ) : ℂ)

  mu_cls : ∀ i < D.R.m, ∀ j hj c, muT (i + 1) (Matrix.GeneralLinearGroup.det (((St j hj).y c).1 * (k j hj ((St j hj).chOf c)).1)) =
    (((t.O u μ).mt (i + 1) ((t.O u μ).dt j c) : ℂˣ) : ℂ)

  mu_mul : ∀ i < D.R.m, muT (i + 1) 1 = 1 ∧ ∀ x ∈ U1 (sigD D), ∀ y ∈ U1 (sigD D), muT (i + 1) (x * y) = muT (i + 1) x * muT (i + 1) y

  mu_alg : ∀ i < D.R.m, ∀ x ∈ U1 (sigD D), muT (i + 1) x ∈ TaylorLogMetric.Qbar

  mu_unr : ∀ i < D.R.m, ∀ x ∈ U1 (sigD D), x ∈ intU D.host.F D.host.E →
    (∀ v, UnderSB t μ v → prV (E := D.host.E) v (x : AfE D.host.F D.host.E) = 1) → muT (i + 1) x = 1

  mu_rat : ∀ i (hi : i < D.R.m), ∃ e : D.what₂.Tau → ℤ, (∀ τ, ((e τ : ℤ) : ℚ) = (D.hc τ).e ⟨i, hi⟩) ∧
    ∀ z : D.host.Eˣ, (z : D.host.E) * D.host.conj (z : D.host.E) = 1 →
      muT (i + 1) (ratId D.host.F D.host.E z) = ∏ τ, TaylorLogMetric.embT D τ (z : D.host.E) ^ e τ
def AdLawB (k : ChainBase St) : Prop := ∃ XiAd muT, AdLawAtB A dtU a k XiAd muT
variable {A dtU a}
theorem latK_basePt {i : ℕ} {hi : i ≤ D.R.m} {β : (St i hi).Ch} (k : basePts ((St i hi).K β).lev)
    (x : GL (Fin (D.R.N i)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) :
    latK D.sp (gramN D i hi) a (x * k.1) ((St i hi).K β).lev.Lb = latK D.sp (gramN D i hi) a x ((St i hi).K β).lev.Lb := by
  unfold latK
  rw [latAd_basePt]
set_option maxHeartbeats 1000000 in

theorem AdLawAt.unmove {k : ChainBase St} {B : AdData t u μ (moveCharts St k)} {Xi : AdDatum (moveCharts St k)}
    {muT : ℕ → (AfE D.host.F D.host.E)ˣ → ℂ} (H : AdLawAt B dtU a Xi muT) : AdLawAtB B.unmove dtU a k Xi.unmove muT where
  read := H.read
  rat i hi β β' x x' x₁ x₁' γ hγ γ' hγ' e e' := H.rat i hi β β' _ _ _ _ γ hγ γ' hγ'
    ((congrArg (· * (k i _ β).1) e).trans (mul_assoc _ _ _)) ((congrArg (· * (k (i + 1) hi β').1) e').trans (mul_assoc _ _ _))
  lev i hi β β' x x' x₁ x₁' κ κ' e e' z := by
    have h := H.lev i hi β β' (x * basePtU (k i _ β)) (x' * basePtU (k (i + 1) hi β')) (x₁ * basePtU (k i _ β)) (x₁' * basePtU (k (i + 1) hi β'))
      (toMoved (k i _ β) κ) (toMoved (k (i + 1) hi β') κ') (mul_toMoved _ _ e) (mul_toMoved _ _ e') z
    rw [← det_toMoved (k i _ β) κ, ← det_toMoved (k (i + 1) hi β') κ', ← chi_toMoved (k i _ β) κ, ← chi_toMoved (k (i + 1) hi β') κ']
    exact h
  away i hi β β' x x' x₁ x₁' h := H.away i hi β β' _ _ _ _ fun v hv =>
    ⟨prV_mul_basePt _ v (h v hv).1, prV_mul_basePt _ v (h v hv).2⟩
  loc i hi β β' x x' := by
    rw [← latK_basePt (k i _ β), ← latK_basePt (k (i + 1) hi β')]
    exact H.loc i hi β β' (x * basePtU (k i _ β)) (x' * basePtU (k (i + 1) hi β'))
  supp i hi β β' x x' := by
    rw [← latK_basePt (k i _ β), ← latK_basePt (k (i + 1) hi β')]
    exact H.supp i hi β β' (x * basePtU (k i _ β)) (x' * basePtU (k (i + 1) hi β'))
  int i hi β β' x x' := H.int i hi β β' _ _
  mu_read := H.mu_read
  mu_cls := H.mu_cls
  mu_mul := H.mu_mul
  mu_alg := H.mu_alg
  mu_unr := H.mu_unr
  mu_rat := H.mu_rat
example {k : ChainBase St} {B : AdData t u μ (moveCharts St k)} (H : AdTie B dtU a) (i : ℕ) (hi : i ≤ D.R.m) (c : (D.chTw u μ).cls i)
    (y : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm)
    (h : Matrix.GeneralLinearGroup.det y.1 = Matrix.GeneralLinearGroup.det (((St i hi).y c).1 * (k i hi ((St i hi).chOf c)).1)) :
    (t.O u μ).dt i c = dtU y := H.dt i hi c y h
end Comparison₂
open Formalism.MainNotions in

def AdLawOfTie : Prop :=
  ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D) (Kc : Formalism.MainNotions.G.Consts) (Y : DivX D) (cX : ExtraC)
    (ex : Extra D L hT Gi Gl Kc Y cX) (t : Formalism.L2.Ker.KerEntTied ex) (u : D.what₂.Word) (μ : D.what₂.Tup) (St : ChainCharts D u μ) (A : AdData t u μ St)
    (dtU : (letI := D.host.cmStar; Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm) →* D.Dt) (a : 𝓞 D.host.E), AdPins A dtU → AdTie A dtU a → AdLaw A dtU a
end GlobalTheory.TwU
end


