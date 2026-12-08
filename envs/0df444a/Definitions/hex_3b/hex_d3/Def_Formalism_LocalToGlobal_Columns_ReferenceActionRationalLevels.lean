-- Prove2me | Definitions.hex_3b.hex_d3.Def_Formalism_LocalToGlobal_Columns_ReferenceActionRationalLevels
-- name    : Formalism_LocalToGlobal_Columns_ReferenceActionRationalLevels
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T02:55:53.729563+00:00
-- url     : https://prove2.me/theorems/3bd36450-6ca0-5189-952c-acd8bf29bce1
-- title:
--   Reference Action Rational Levels
-- statement:
--   Definitions and structural lemmas for Reference Action Rational Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReferenceActionRationalLevels.lean

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_60.hex_5f.Def_Formalism_FormalDegreeBessel_FdegFactorial
import Theorems.hex_3e.hex_6a.Thm_Formalism_BasicNotions_finite_places_over
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3a.hex_f0.Thm_Formalism_DivisionValues_lattice_gluing
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_bb.hex_d1.Thm_Formalism_L2_Col_DstarC_pos
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_40.hex_f8.Thm_Formalism_L2_Col_MramH_L
import Theorems.hex_85.hex_1d.Thm_Formalism_L2_Col_MramH_good
import Theorems.hex_70.hex_87.Thm_Formalism_L2_Col_MramH_mu
import Theorems.hex_2e.hex_ae.Thm_Formalism_L2_Col_MramH_muMax_le
import Theorems.hex_56.hex_9c.Thm_Formalism_L2_Col_MtildeH_good
import Theorems.hex_de.hex_29.Thm_Formalism_L2_Col_Mu0H_good
import Theorems.hex_fc.hex_1e.Thm_Formalism_L2_Col_NlamG_eq_map
import Theorems.hex_44.hex_42.Thm_Formalism_L2_Col_NlamG_of_seenBarC
import Theorems.hex_32.hex_ec.Thm_Formalism_L2_Col_Sizes_T_big
import Theorems.hex_34.hex_25.Thm_Formalism_L2_Col_VrC_fcoord
import Theorems.hex_28.hex_1b.Thm_Formalism_L2_Col_VrC_isometry
import Theorems.hex_11.hex_c3.Thm_Formalism_L2_Col_XuC_pos
import Theorems.hex_88.hex_10.Thm_Formalism_L2_Col_XuC_pow
import Theorems.hex_6c.hex_9a.Thm_Formalism_L2_Col_atW_mono
import Theorems.hex_e2.hex_5d.Thm_Formalism_L2_Col_atW_restrictScalars
import Theorems.hex_c0.hex_70.Thm_Formalism_L2_Col_card_MramH_eq
import Theorems.hex_0d.hex_4c.Thm_Formalism_L2_Col_card_MramH_pos
import Theorems.hex_23.hex_7d.Thm_Formalism_L2_Col_card_Mu0H
import Theorems.hex_3f.hex_00.Thm_Formalism_L2_Col_dstarC_pos__3f00d8
import Theorems.hex_33.hex_e5.Thm_Formalism_L2_Col_eq_prW_of_mem
import Theorems.hex_3e.hex_fb.Thm_Formalism_L2_Col_exists_isUnifW
import Theorems.hex_ac.hex_cc.Thm_Formalism_L2_Col_finrank_MfV_eq
import Theorems.hex_6d.hex_1e.Thm_Formalism_L2_Col_le_of_atW_le
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_bd.hex_d9.Thm_Formalism_L2_Col_mem_scalW_iff
import Theorems.hex_3a.hex_64.Thm_Formalism_L2_Col_mtKOk
import Theorems.hex_73.hex_41.Thm_Formalism_L2_Col_mtK_good
import Theorems.hex_3c.hex_08.Thm_Formalism_L2_Col_mtK_rat
import Theorems.hex_8b.hex_67.Thm_Formalism_L2_Col_mtOk
import Theorems.hex_48.hex_02.Thm_Formalism_L2_Col_mt_good
import Theorems.hex_00.hex_ae.Thm_Formalism_L2_Col_mt_rat
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_ad.hex_2b.Thm_Formalism_L2_Col_mtildeK_good
import Theorems.hex_a9.hex_9e.Thm_Formalism_L2_Col_mtildeK_rat
import Theorems.hex_4a.hex_8f.Thm_Formalism_L2_Col_mtildeOk
import Theorems.hex_b2.hex_6c.Thm_Formalism_L2_Col_mtilde_good
import Theorems.hex_07.hex_5f.Thm_Formalism_L2_Col_mtilde_rat
import Theorems.hex_1f.hex_db.Thm_Formalism_L2_Col_natCast_prW_mem
import Theorems.hex_05.hex_5f.Thm_Formalism_L2_Col_ow_smul_def
import Theorems.hex_4f.hex_cb.Thm_Formalism_L2_Col_prW_eq_unit_mul_pow
import Theorems.hex_b7.hex_6b.Thm_Formalism_L2_Col_prW_prime
import Theorems.hex_b4.hex_25.Thm_Formalism_L2_Col_ramInclH_injective
import Theorems.hex_80.hex_30.Thm_Formalism_L2_Col_ramInclH_norm
import Theorems.hex_e6.hex_60.Thm_Formalism_L2_Col_scalW_eq_locScal
import Theorems.hex_cc.hex_16.Thm_Formalism_L2_Col_scalW_one
import Theorems.hex_af.hex_31.Thm_Formalism_L2_Col_seenC_or_seenBarC
import Theorems.hex_c0.hex_53.Thm_Formalism_L2_Col_variation_col
import Theorems.hex_6c.hex_5b.Thm_Formalism_L2_DIV_incl_inj
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_03.hex_5d.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_local_ideal_pow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_bb.hex_0e.Thm_P2M_Formalism_L2_Col_propZ_col__493b762e9d72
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
attribute [local simp] Formalism.L2.Host.algC_coe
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
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
structure ColObj (K : Type) [Field K] [NumberField K] [StarRing K] (I : Type) where

  f : ℕ

  k : ℕ

  m : ℕ

  T : I → ℕ

  Mf : I → HLat K

  M : I → HLat K

  incl : ∀ u, (M u).V →ₗ[K] (Mf u).V

  Vr : ∀ u, InfinitePlace K → Matrix (Mf u).ι (M u).ι ℂ

  dstar : I → ℝ

  overPi : I → HeightOneSpectrum (𝓞 K) → Prop

  Nlam : ∀ u, HeightOneSpectrum (𝓞 K) → Submodule (𝓞 K) (M u).V

  lamT : I → ℝ

  Nu : ∀ u, Submodule (𝓞 K) (M u).V

  supp : Finset (HeightOneSpectrum (𝓞 K))

  sg : I → HeightOneSpectrum (𝓞 K) → ℝ

  tau : HeightOneSpectrum (𝓞 K) → ℝ

  zLow : I → ℝ

  zUp : I → ℝ

  Dstar : ℝ

  Xu : I → ℝ

  xLow : ℝ

  xUp : ℝ

  xVar : ℝ

  Mtil : HLat K
namespace ColObj
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} (C : ColObj K I)
def S : Finset (Formalism.LFunctionChainParameters.slopeLatticeData.FinPl K) := C.supp.map (plEquiv K).toEmbedding
def sgExpW (u : I) (w : HeightOneSpectrum (𝓞 K)) : ℤ := ⌊(eW w : ℝ) * C.sg u w⌋
def sgExp (u : I) : Formalism.LFunctionChainParameters.slopeLatticeData.FinPl K →₀ ℤ :=
  Finsupp.indicator C.S fun z _ => C.sgExpW u ((plEquiv K).symm z)
def tauExpW (w : HeightOneSpectrum (𝓞 K)) : ℤ := ⌊(eW w : ℝ) * C.tau w⌋
def tauExp : Formalism.LFunctionChainParameters.slopeLatticeData.FinPl K →₀ ℤ :=
  Finsupp.indicator C.S fun z _ => C.tauExpW ((plEquiv K).symm z)
def ItM (u : I) : Submodule (𝓞 K) (C.M u).V :=
  Formalism.HermitianLatticesTheory.idealSmul ((Formalism.LFunctionChainParameters.slopeLatticeData.idealPow C.tauExp : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    Submodule (𝓞 K) K) (C.M u).L
def Npr (u : I) : Submodule (𝓞 K) (C.M u).V := Formalism.LFunctionChainParameters.slopeLatticeData.modLat (C.sgExp u) (C.Nu u)
@[reducible] def NuH (u : I) : HLat K := Formalism.L2.GlobalTheoryTheory.HLatOps.withL (C.M u) (C.Nu u)
@[reducible] def NprH (u : I) : HLat K := Formalism.L2.GlobalTheoryTheory.HLatOps.withL (C.M u) (C.Npr u)
def lenMN (u : I) (w : HeightOneSpectrum (𝓞 K)) : ℚ := lenUW w (C.M u).L (C.Nu u)
def du (u : I) : ℕ := Fintype.card (C.M u).ι
def dM (u : I) : ℕ := Fintype.card (C.Mf u).ι
theorem mem_S (z : Formalism.LFunctionChainParameters.slopeLatticeData.FinPl K) : z ∈ C.S ↔ (plEquiv K).symm z ∈ C.supp := by
  unfold S
  rw [Finset.mem_map_equiv]
theorem plEquiv_mem_S (w : HeightOneSpectrum (𝓞 K)) : plEquiv K w ∈ C.S ↔ w ∈ C.supp := by
  rw [mem_S, Equiv.symm_apply_apply]
theorem tauExp_of_mem {w : HeightOneSpectrum (𝓞 K)} (h : w ∈ C.supp) : C.tauExp (plEquiv K w) = C.tauExpW w := by
  unfold tauExp
  rw [Finsupp.indicator_of_mem ((C.plEquiv_mem_S w).2 h), Equiv.symm_apply_apply]
theorem tauExp_of_not_mem {w : HeightOneSpectrum (𝓞 K)} (h : w ∉ C.supp) : C.tauExp (plEquiv K w) = 0 := by
  unfold tauExp
  exact Finsupp.indicator_of_notMem (fun h' => h ((C.plEquiv_mem_S w).1 h')) _
end ColObj
structure ColIface (K : Type) [Field K] [NumberField K] [StarRing K] (I : Type) extends ColObj K I where

  cplx : IsTotallyComplex K
  f_pos : 0 < f

  T_prime : ∀ u, (T u).Prime

  T_big : ∀ u, 4 * f ≤ T u

  Mf_good : ∀ u, (Mf u).Good

  M_good : ∀ u, (M u).Good
  incl_inj : ∀ u, Function.Injective (incl u)

  incl_norm : ∀ u v (x : (M u).V),
    Formalism.HermitianLatticesTheory.normAt (M u).b (M u).X v x = Formalism.HermitianLatticesTheory.normAt (Mf u).b (Mf u).X v (incl u x)

  M_L : ∀ u, (M u).L = (Mf u).L.comap ((incl u).restrictScalars (𝓞 K))

  Vr_iso : ∀ u v, (Vr u v)ᴴ * Vr u v = 1

  Vr_fcoord : ∀ u v (x : (M u).V),
    Formalism.HermitianLatticesTheory.fcoord (Mf u).b (Mf u).X v (incl u x) = (Vr u v).mulVec (Formalism.HermitianLatticesTheory.fcoord (M u).b (M u).X v x)

  rank_full : ∀ u, (Fintype.card (Mf u).ι : ℝ) = dstar u * ((T u : ℝ) ^ k - 1) ^ f
  dstar_pos : ∀ u, 0 < dstar u

  rank_ram : ∀ u, (Fintype.card (M u).ι : ℝ) = (Fintype.card (Mf u).ι : ℝ) * (1 - 1 / ((T u : ℝ) - 1)) ^ f
  rank_pos : ∀ u, 0 < Fintype.card (M u).ι

  slope_ram : ∀ u, (M u).mu = (Mf u).mu - (f : ℝ) * Real.log ((T u : ℝ) - 1) / ((T u : ℝ) - 2)

  slopeMax_ram : ∀ u, (M u).muMax ≤ (Mf u).muMax

  Nlam_le : ∀ u w, prW w = T u → atW w (Nlam u w) ≤ atW w (M u).L

  Nlam_bar : ∀ u w, prW w = T u → ¬ overPi u w → atW w (Nlam u w) = atW w (M u).L

  Nlam_len : ∀ u w, prW w = T u →
    ((lenUW w (M u).L (Nlam u w) : ℚ) : ℝ) ≤ (Fintype.card (Mf u).ι : ℝ) * lamT u
  lamT_nonneg : ∀ u, 0 ≤ lamT u

  Nu_fg : ∀ u, (Nu u).FG

  Nu_comm : ∀ u, ∃ c : 𝓞 K, c ≠ 0 ∧ ∀ y ∈ (M u).L, c • y ∈ Nu u

  Nu_atT : ∀ u w, prW w = T u → atW w (Nu u) = atW w (Nlam u w)

  Nu_off : ∀ u w, w ∉ supp → atW w (Nu u) = atW w (M u).L

  Nu_le_ItM : ∀ u, Nu u ≤ toColObj.ItM u

  tau_nonneg : ∀ w, 0 ≤ tau w

  tau_eq_zero_at_T : ∀ u w, prW w = T u → tau w = 0

  supp_alt : ∀ u w, prW w = T u → w ∈ supp

  supp_sat : ∀ w ∈ supp, ∀ w', prW w' = prW w → w' ∈ supp

  propZ_low : ∀ u, zLow u ≤ (Mf u).mu

  propZ_up : ∀ u, (Mf u).muMax ≤ zUp u
  Dstar_pos : 0 < Dstar
  Xu_pos : ∀ u, 0 < Xu u

  Xu_pow : ∀ u, Xu u ^ (f * k) = Dstar / dstar u
  log_height_lower_bound : ∀ u, xLow ≤ Real.log (Xu u)
  log_height_upper_bound : ∀ u, Real.log (Xu u) ≤ xUp
  log_height_variation_bound : ∀ u u', |Real.log (Xu u) - Real.log (Xu u')| ≤ xVar

  Mtil_good : Mtil.Good
section Places
variable {K : Type} [Field K] [NumberField K]
end Places
structure ColObj.RecJoint (D : D7) (C : ColObj D.what₂.LL D.what₂.Word) where
  isoF : ∀ u, Formalism.L2.GlobalTheoryTheory.HLatOps.Iso ((D.fm u).lat 0) (C.Mf u)
  isoN : ∀ u, Formalism.L2.GlobalTheoryTheory.HLatOps.Iso (D.div.Nu u) (C.NprH u)
  comm : ∀ u (x : (D.div.Nu u).V), C.incl u ((isoN u).e x) = (isoF u).e (D.nuIn u x)
  mram : ∀ u, (DV.MramL D u).map ((isoN u).e.toLinearMap.restrictScalars (𝓞 D.what₂.LL)) = (C.M u).L
  T_eq : ∀ u, (D.mem u).A.T = C.T u

  f_eq : C.f = D.R.f
  k_eq : C.k = D.R.k
  m_eq : C.m = D.R.m

  Dstar_eq : C.Dstar = D.what₂.Dstar

  duStar_eq : ∀ u, ((D.mem u).A.duStar : ℝ) = C.dstar u
namespace ColIface
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} (C : ColIface K I)
end ColIface
section Sig
open Formalism.L2.GlobalTheoryTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type}
end Sig
section Glue
variable {K : Type} [Field K] [NumberField K]
section
variable {V V' : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
theorem mem_localization_iff (w : HeightOneSpectrum (𝓞 K)) (L : Submodule (𝓞 K) V) (x : V) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L ↔ ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • x ∈ L := by
  rw [← atW_restrictScalars]
  exact mem_atW_iff
theorem localizedAt_eq_iff_localized_eq (w : HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V) :
    atW w A = atW w B ↔ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal A = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal B := by
  rw [← atW_restrictScalars, ← atW_restrictScalars]
  exact (Submodule.restrictScalars_injective (𝓞 K) (Ow w) V).eq_iff.symm
theorem isLattice_map_equiv (e : V ≃ₗ[K] V') {L : Submodule (𝓞 K) V} (h : Submodule.IsLattice K L) :
    Submodule.IsLattice K (L.map (e.toLinearMap.restrictScalars (𝓞 K))) where
  fg := h.fg.map _
  span_eq_top := by
    have h1 : ((L.map (e.toLinearMap.restrictScalars (𝓞 K)) : Submodule (𝓞 K) V') : Set V') = e.toLinearMap '' (L : Set V) := rfl
    rw [h1, ← Submodule.map_span, h.span_eq_top, Submodule.map_top, LinearEquiv.range]
theorem locP_map_equiv (e : V ≃ₗ[K] V') (w : HeightOneSpectrum (𝓞 K)) (L : Submodule (𝓞 K) V) :
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (L.map (e.toLinearMap.restrictScalars (𝓞 K))) =
      (Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L).map (e.toLinearMap.restrictScalars (𝓞 K)) := by
  ext y
  rw [mem_localization_iff]
  constructor
  · rintro ⟨s, hs, x, hx, e1⟩
    refine ⟨e.symm y, (mem_localization_iff w L _).2 ⟨s, hs, ?_⟩, e.apply_symm_apply y⟩
    have e2 : e x = s • y := e1
    have e3 : s • e.symm y = x := by
      rw [← algebraMap_smul K s (e.symm y), ← map_smul, algebraMap_smul, ← e2, e.symm_apply_apply]
    rw [e3]
    exact hx
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, h1⟩ := (mem_localization_iff w L x).1 hx
    refine ⟨s, hs, s • x, h1, ?_⟩
    show e (s • x) = s • e x
    rw [← algebraMap_smul K s x, map_smul, algebraMap_smul]
end
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]
theorem glueW (L0 : Submodule (𝓞 K) V) (L : HeightOneSpectrum (𝓞 K) → Submodule (𝓞 K) V)
    (h0 : Submodule.IsLattice K L0) (hL : ∀ w, Submodule.IsLattice K (L w))
    (hfin : {w : HeightOneSpectrum (𝓞 K) | Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (L w) ≠ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L0}.Finite) :
    Submodule.IsLattice K (⨅ w : HeightOneSpectrum (𝓞 K), Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (L w)) ∧
      ∀ w : HeightOneSpectrum (𝓞 K),
        Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (⨅ w : HeightOneSpectrum (𝓞 K), Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (L w)) =
          Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (L w) := by
  let e : V ≃ₗ[K] (Fin (finrank K V) → K) := (Module.finBasis K V).equivFun
  have hinj : Function.Injective (e.toLinearMap.restrictScalars (𝓞 K)) := e.injective
  have : Nonempty (HeightOneSpectrum (𝓞 K)) := nonempty_places K
  have hG : Formalism.DivisionValues.glueLat (fun w => (L w).map (e.toLinearMap.restrictScalars (𝓞 K))) =
      (⨅ w : HeightOneSpectrum (𝓞 K), Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (L w)).map (e.toLinearMap.restrictScalars (𝓞 K)) := by
    unfold Formalism.DivisionValues.glueLat
    rw [Submodule.map_iInf _ hinj]
    exact iInf_congr fun w => locP_map_equiv e w (L w)
  have hf' : {w : HeightOneSpectrum (𝓞 K) |
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal ((L w).map (e.toLinearMap.restrictScalars (𝓞 K))) ≠
        Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (L0.map (e.toLinearMap.restrictScalars (𝓞 K)))}.Finite := by
    refine hfin.subset fun w hw h1 => hw ?_
    rw [locP_map_equiv, locP_map_equiv, h1]
  obtain ⟨h1, h2⟩ := Formalism.DivisionValues.lattice_gluing K (finrank K V) (L0.map (e.toLinearMap.restrictScalars (𝓞 K)))
    (fun w => (L w).map (e.toLinearMap.restrictScalars (𝓞 K))) (isLattice_map_equiv e h0)
    (fun w => isLattice_map_equiv e (hL w)) hf'
  rw [hG] at h1 h2
  constructor
  · have h3 := isLattice_map_equiv e.symm h1
    have h4 : ((⨅ w : HeightOneSpectrum (𝓞 K), Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (L w)).map
        (e.toLinearMap.restrictScalars (𝓞 K))).map (e.symm.toLinearMap.restrictScalars (𝓞 K)) =
        ⨅ w : HeightOneSpectrum (𝓞 K), Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (L w) := by
      rw [← Submodule.map_comp]
      convert Submodule.map_id _
      ext x
      exact e.symm_apply_apply x
    rw [h4] at h3
    exact h3
  · intro w
    have h3 := h2 w
    rw [locP_map_equiv, locP_map_equiv] at h3
    exact Submodule.map_injective_of_injective hinj h3
theorem finite_places_over {n : ℕ} (hn : n ≠ 0) : {w : HeightOneSpectrum (𝓞 K) | ((n : ℕ) : 𝓞 K) ∈ w.asIdeal}.Finite := by
  have hn' : ((n : ℕ) : 𝓞 K) ≠ 0 := by exact_mod_cast hn
  refine (divs ((n : ℕ) : 𝓞 K)).finite_toSet.subset fun w hw => ?_
  exact Finset.mem_coe.2 ((mem_divs hn' w).2 hw)
theorem exists_smul_le_of_lattice {M N : Submodule (𝓞 K) V} (hM : M.FG) (hN : Submodule.IsLattice K N) :
    ∃ c : 𝓞 K, c ≠ 0 ∧ ∀ y ∈ M, c • y ∈ N := by
  have key : ∀ x : V, ∃ c : 𝓞 K, c ≠ 0 ∧ c • x ∈ N := by
    intro x
    have hx : x ∈ Submodule.span K (N : Set V) := by rw [hN.span_eq_top]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by rwa [one_smul]⟩
    | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact N.zero_mem⟩
    | add y z _ _ hy hz =>
      obtain ⟨c, hc, h1⟩ := hy
      obtain ⟨d, hd, h2⟩ := hz
      refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
      have e1 : (c * d) • y = d • (c • y) := by rw [mul_comm, mul_smul]
      have e2 : (c * d) • z = c • (d • z) := mul_smul c d z
      rw [smul_add, e1, e2]
      exact N.add_mem (N.smul_mem d h1) (N.smul_mem c h2)
    | smul a y _ hy =>
      obtain ⟨c, hc, h1⟩ := hy
      obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) a
      refine ⟨c * d, mul_ne_zero hc (nonZeroDivisors.ne_zero d.2), ?_⟩
      have h2 : ((d : 𝓞 K)) • (a • y) = n • y := by
        rw [← algebraMap_smul K (d : 𝓞 K) (a • y), smul_smul, mul_comm, hnd, algebraMap_smul]
      rw [mul_smul, h2, smul_comm]
      exact N.smul_mem n h1
  obtain ⟨s, hs⟩ := hM
  classical
  choose c hc hcs using key
  refine ⟨∏ x ∈ s, c x, Finset.prod_ne_zero_iff.2 fun x _ => hc x, ?_⟩
  intro y hy
  rw [← hs] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rw [← Finset.mul_prod_erase s c hx, mul_comm, mul_smul]
    exact N.smul_mem _ (hcs x)
  | zero => rw [smul_zero]; exact N.zero_mem
  | add y z _ _ hy hz => rw [smul_add]; exact N.add_mem hy hz
  | smul a y _ hy => rw [smul_comm]; exact N.smul_mem a hy
end Glue
section ItMLoc
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem atW_idealPow_smul (w : HeightOneSpectrum (𝓞 K)) {ϖ : 𝓞 K} (hϖ : IsUnifW w ϖ)
    (n : Formalism.LFunctionChainParameters.slopeLatticeData.FinPl K →₀ ℤ) (M : Submodule (𝓞 K) V) :
    atW w (Formalism.HermitianLatticesTheory.idealSmul ((Formalism.LFunctionChainParameters.slopeLatticeData.idealPow n : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
      Submodule (𝓞 K) K) M) = scalW w (algebraMap (𝓞 K) K ϖ ^ n (plEquiv K w)) M := by
  rw [scalW_eq_locScal]
  exact @Formalism.LFunctionChainParameters.slopeLatticeData.local_ideal_pow K V _ _ _ _ _ _ (plEquiv K w) (owModule w V) (owTowerO w V) ϖ hϖ.1 hϖ.2 n M
theorem atW_prW_pow_le (w : HeightOneSpectrum (𝓞 K)) {ϖ : 𝓞 K} (hϖ : IsUnifW w ϖ) (t : ℕ) (M : Submodule (𝓞 K) V) :
    atW w (M.map ((((prW w : ℕ) : 𝓞 K) ^ t) • (LinearMap.id : V →ₗ[𝓞 K] V))) ≤
      scalW w (algebraMap (𝓞 K) K ϖ ^ (((eW w * t : ℕ) : ℤ))) M := by
  unfold atW
  rw [Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨u, hu⟩ := prW_eq_unit_mul_pow w hϖ.irreducible
  have h1 : ((prW w : ℕ) : K) = algebraMap (Ow w) K (u : Ow w) * algebraMap (𝓞 K) K ϖ ^ eW w := by
    have h2 := congrArg (algebraMap (Ow w) K) hu
    rw [map_natCast, map_mul, map_pow, ← IsScalarTower.algebraMap_apply (𝓞 K) (Ow w) K] at h2
    exact h2
  have h3 : ((((prW w : ℕ) : 𝓞 K) ^ t) • (LinearMap.id : V →ₗ[𝓞 K] V)) y =
      ((u : Ow w) ^ t) • ((algebraMap (𝓞 K) K ϖ ^ (((eW w * t : ℕ) : ℤ))) • y) := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, ow_smul_def, smul_smul, ← algebraMap_smul K ((((prW w : ℕ) : 𝓞 K)) ^ t) y,
      map_pow, map_pow, map_natCast, h1, mul_pow, ← pow_mul, zpow_natCast]
  rw [h3]
  exact Submodule.smul_mem _ _ (mem_scalW_iff.2 ⟨y, Submodule.subset_span hy, rfl⟩)
theorem atW_le_prW_pow (w : HeightOneSpectrum (𝓞 K)) {ϖ : 𝓞 K} (hϖ : IsUnifW w ϖ) (t : ℕ) {A M : Submodule (𝓞 K) V}
    (h : ∀ x ∈ A, ∃ y ∈ M, (((prW w : ℕ) : 𝓞 K) ^ t) • y = x) :
    atW w A ≤ scalW w (algebraMap (𝓞 K) K ϖ ^ (((eW w * t : ℕ) : ℤ))) M := by
  refine le_trans ?_ (atW_prW_pow_le w hϖ t M)
  refine atW_mono w fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := h x hx
  exact ⟨y, hy, rfl⟩
end ItMLoc
section NuSpec
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
theorem iface_MramL_isLattice (hX : X.Ok) (u : Pr.Word) : Submodule.IsLattice X.K (MramL W Ch u) :=
  ⟨(MramH_good W Ch hX u).2.1, (MramH_good W Ch hX u).2.2⟩
theorem finite_prW {K : Type} [Field K] [NumberField K] (p : ℕ) : {w : HeightOneSpectrum (𝓞 K) | prW w = p}.Finite := by
  by_cases hp : p = 0
  · refine Set.Finite.subset Set.finite_empty fun w hw => ?_
    exact absurd (hw.trans hp) (prW_prime w).ne_zero
  · refine (finite_places_over (K := K) hp).subset fun w hw => ?_
    show ((p : ℕ) : 𝓞 K) ∈ w.asIdeal
    rw [← (show prW w = p from hw)]
    exact natCast_prW_mem w
theorem localLattice_at_T_eq {u : Pr.Word} (Sv : Serv W Ch u) (w : HeightOneSpectrum (𝓞 X.K)) (h : prW w = Pr.T u) :
    NuAt Sv w = NlamG W Ch u w := by
  unfold NuAt
  rw [if_pos (by rw [← h]; exact natCast_prW_mem w)]
theorem NuAt_of_served (hPr : Pr.Ok) {u : Pr.Word} (Sv : Serv W Ch u) (w : HeightOneSpectrum (𝓞 X.K)) (h : prW w ≠ Pr.T u)
    (hs : prW w ∈ Sv.served) : NuAt Sv w = Sv.NP w := by
  unfold NuAt
  rw [if_neg fun h1 => h (eq_prW_of_mem w (hPr.T_prime u) h1).symm, if_pos hs]
theorem NuAt_off (hPr : Pr.Ok) {u : Pr.Word} (Sv : Serv W Ch u) (w : HeightOneSpectrum (𝓞 X.K)) (h : prW w ≠ Pr.T u)
    (hs : prW w ∉ Sv.served) : NuAt Sv w = MramL W Ch u := by
  unfold NuAt
  rw [if_neg fun h1 => h (eq_prW_of_mem w (hPr.T_prime u) h1).symm, if_neg hs]
theorem NlamG_isLattice (hX : X.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K))
    (hinj : Function.Injective (TUmR W Ch u w)) : Submodule.IsLattice X.K (NlamG W Ch u w) := by
  have : Module.Finite X.K (MramV W Ch u) := Module.Finite.of_basis (MramH W Ch hX u).b
  have h1 := isLattice_map_equiv (LinearEquiv.ofInjectiveEndo (TUmR W Ch u w) hinj) (iface_MramL_isLattice (W := W) (Ch := Ch) hX u)
  rw [NlamG_eq_map]
  have h2 : (LinearEquiv.ofInjectiveEndo (TUmR W Ch u w) hinj).toLinearMap = TUmR W Ch u w :=
    LinearMap.ext fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo (TUmR W Ch u w) hinj) x
  rw [h2] at h1
  exact h1
theorem NuC_spec (hX : X.Ok) (hPr : Pr.Ok) {u : Pr.Word} (Sv : Serv W Ch u)
    (hN : ∀ w, prW w = Pr.T u → Submodule.IsLattice X.K (NlamG W Ch u w))
    (hP : ∀ w, prW w ∈ Sv.served → Submodule.IsLattice X.K (Sv.NP w)) :
    Submodule.IsLattice X.K (NuC Sv) ∧
      ∀ w : HeightOneSpectrum (𝓞 X.K), Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (NuC Sv) = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (NuAt Sv w) := by
  have : Module.Finite X.K (MramV W Ch u) := Module.Finite.of_basis (MramH W Ch hX u).b
  refine glueW (MramL W Ch u) (NuAt Sv) (iface_MramL_isLattice hX u) (fun w => ?_) ?_
  · by_cases h : prW w = Pr.T u
    · rw [localLattice_at_T_eq Sv w h]
      exact hN w h
    · by_cases hs : prW w ∈ Sv.served
      · rw [NuAt_of_served hPr Sv w h hs]
        exact hP w hs
      · rw [NuAt_off hPr Sv w h hs]
        exact iface_MramL_isLattice hX u
  · refine ((finite_prW (K := X.K) (Pr.T u)).union
      (Sv.served.finite_toSet.biUnion fun p _ => finite_prW (K := X.K) p)).subset fun w hw => ?_
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    apply hw
    rw [NuAt_off hPr Sv w hc.1 fun hs => hc.2 (Set.mem_biUnion (Finset.mem_coe.2 hs) rfl)]
theorem NuC_isLattice (hX : X.Ok) (hPr : Pr.Ok) {u : Pr.Word} (Sv : Serv W Ch u)
    (hN : ∀ w, prW w = Pr.T u → Submodule.IsLattice X.K (NlamG W Ch u w))
    (hP : ∀ w, prW w ∈ Sv.served → Submodule.IsLattice X.K (Sv.NP w)) : Submodule.IsLattice X.K (NuC Sv) :=
  (NuC_spec hX hPr Sv hN hP).1
theorem NuC_locP (hX : X.Ok) (hPr : Pr.Ok) {u : Pr.Word} (Sv : Serv W Ch u)
    (hN : ∀ w, prW w = Pr.T u → Submodule.IsLattice X.K (NlamG W Ch u w))
    (hP : ∀ w, prW w ∈ Sv.served → Submodule.IsLattice X.K (Sv.NP w)) (w : HeightOneSpectrum (𝓞 X.K)) :
    atW w (NuC Sv) = atW w (NuAt Sv w) :=
  (localizedAt_eq_iff_localized_eq w _ _).2 ((NuC_spec hX hPr Sv hN hP).2 w)
theorem localization_at_T_eq (hX : X.Ok) (hPr : Pr.Ok) {u : Pr.Word} (Sv : Serv W Ch u)
    (hN : ∀ w, prW w = Pr.T u → Submodule.IsLattice X.K (NlamG W Ch u w))
    (hP : ∀ w, prW w ∈ Sv.served → Submodule.IsLattice X.K (Sv.NP w)) (w : HeightOneSpectrum (𝓞 X.K)) (h : prW w = Pr.T u) :
    atW w (NuC Sv) = atW w (NlamG W Ch u w) := by
  rw [NuC_locP hX hPr Sv hN hP w, localLattice_at_T_eq Sv w h]
theorem atW_NuC_served (hX : X.Ok) (hPr : Pr.Ok) {u : Pr.Word} (Sv : Serv W Ch u)
    (hN : ∀ w, prW w = Pr.T u → Submodule.IsLattice X.K (NlamG W Ch u w))
    (hP : ∀ w, prW w ∈ Sv.served → Submodule.IsLattice X.K (Sv.NP w)) (w : HeightOneSpectrum (𝓞 X.K)) (h : prW w ≠ Pr.T u)
    (hs : prW w ∈ Sv.served) : atW w (NuC Sv) = atW w (Sv.NP w) := by
  rw [NuC_locP hX hPr Sv hN hP w, NuAt_of_served hPr Sv w h hs]
theorem atW_NuC_off (hX : X.Ok) (hPr : Pr.Ok) {u : Pr.Word} (Sv : Serv W Ch u)
    (hN : ∀ w, prW w = Pr.T u → Submodule.IsLattice X.K (NlamG W Ch u w))
    (hP : ∀ w, prW w ∈ Sv.served → Submodule.IsLattice X.K (Sv.NP w)) (w : HeightOneSpectrum (𝓞 X.K)) (h : prW w ≠ Pr.T u)
    (hs : prW w ∉ Sv.served) : atW w (NuC Sv) = atW w (MramL W Ch u) := by
  rw [NuC_locP hX hPr Sv hN hP w, NuAt_off hPr Sv w h hs]
end NuSpec
section SgFin
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type}
end SgFin
structure ScNum where

  sc : Formalism.BasicNotions.Scale

  Sc : ℝ

  C0 : ℝ

  eta : ℝ
def ScNum.CY (_ : ScNum) : ℝ := 9
@[simp] theorem ScNum.CY_eq (n : ScNum) : n.CY = 9 := rfl
def ScNum.GSizeCY {X : Fields} (Pr : Primes X) (n : ScNum) : Prop := ∀ i, Real.log (Pr.g i) ≤ n.CY * n.sc.L
def logAvC (X : Fields) (n : ScNum) : ℝ := Real.log (n.sc.a * vC X)
section Conc
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
def WtauC (u : Pr.Word) (τ : X.Tau) : ℕ :=
  (Finset.range (R.m + 1)).sup fun j => Finset.univ.sup fun i : Fin (R.N j) =>
    if i.1 = 0 ∧ τ ∈ W.tops then 0 else ((W.lamTrue u j τ).w i).natAbs
def lambdaConstant (u : Pr.Word) : ℝ :=
  (R.m : ℝ) * ∑ τ ∈ W.tops, ((W.aTop u τ : ℝ) / (R.k : ℝ) + 2 * (WtauC W u τ : ℝ) + (R.k : ℝ) - 1)
def cZC (C₀ : ℝ) : ℝ := if h : 0 ≤ C₀ then Classical.choose (propZ_col' C₀ h) else 0
theorem cZC_spec {C₀ : ℝ} (h : 0 ≤ C₀) : 0 ≤ cZC C₀ ∧ ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
    (Ch : Chars X Pr R.m) (hX : X.Ok) (_ : Pr.Ok) (_ : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) (a b' L eta S : ℝ),
    NumbersC Pr R u C₀ a b' L eta S → WtWin W u C₀ a b' S → SummandSlopeAtDecoratedLattice W Ch u → MaxSlopeSummandWithConstant W Ch u C₀ →
    (∀ τ, DualSlope X.K (W.lamTrue u 0 τ)) → (∀ τ, MaxSlopeNablaBound X.K (kap_succ R) (W.lamTrue u 0 τ)) →
    ZiiC W u (cZC C₀) a b' L S ≤ (Mu0H W Ch hX u).mu ∧ (Mu0H W Ch hX u).muMax ≤ ZiiiC W u (cZC C₀) a b' L S := by
  unfold cZC
  rw [dif_pos h]
  exact Classical.choose_spec (propZ_col' C₀ h)
def xLowC (n : ScNum) : ℝ :=
  (∑ j : Fin R.m, (1 / (X.f : ℝ)) * ∑ τ, Real.log ((((W.row τ).e j : ℚ) : ℝ) * vC X / Real.pi))
    + (R.m : ℝ) * ∑ i, Real.log (Pr.g i) - 11 * n.sc.L
def xUpC (R : Ranks) (n : ScNum) : ℝ := (15 + 3 * n.CY) * (R.m : ℝ) * n.sc.L
def xVarC (R : Ranks) : ℝ := 1 + Real.log (R.k : ℝ) + 2 / (R.k : ℝ)
def lamRowC (S : RowPar R) : Fin R.r → ℝ := fun i =>
  if h : i.val < R.k - 1 then (S.v ⟨i.val, h⟩ : ℝ)
  else if h' : i.val - (R.k - 1) < R.m then -(S.b ⟨i.val - (R.k - 1), h'⟩ : ℝ) else 0
def dsigC (τ : X.Tau) : ℝ := Formalism.QuantumDeterminants.fdegHC (lamRowC (W.row τ))
structure ColArg where

  num : ScNum

  served : Finset ℕ

  tauP : ℕ → ℕ

  yM : ∀ u, HeightOneSpectrum (𝓞 X.K) → Submodule (𝓞 X.K) (MfV W Ch u)

  supp : Finset (HeightOneSpectrum (𝓞 X.K))

  sg : Pr.Word → HeightOneSpectrum (𝓞 X.K) → ℝ

  sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)

  Sq : Set ℕ
variable {W Ch} (hX : X.Ok) (A : ColArg W Ch)
def ColArg.dsig (_ : ColArg W Ch) : X.Tau → ℝ := dsigC W
def ColArg.Sv (u : Pr.Word) : Serv W Ch u := ⟨A.served, A.yM u, fun w => A.tauP (prW w)⟩
open Classical in

def ColArg.tau (w : HeightOneSpectrum (𝓞 X.K)) : ℝ := if prW w ∈ A.served then (A.tauP (prW w) : ℝ) else 0
variable (W Ch) in

def ColArg.ofTau (num : ScNum) (supp : Finset (HeightOneSpectrum (𝓞 X.K))) (sg : Pr.Word → HeightOneSpectrum (𝓞 X.K) → ℝ)
    (tau : ℕ → ℝ) (yM : ∀ u, HeightOneSpectrum (𝓞 X.K) → Submodule (𝓞 X.K) (MfV W Ch u))
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sq : Set ℕ) : ColArg W Ch where
  num := num
  served := by classical exact (supp.image prW).filter fun p => tau p ≠ 0
  tauP p := ⌊tau p⌋₊
  yM := yM
  supp := supp
  sg := sg
  sel := sel
  Sq := Sq
variable (W Ch) in

def colObj : ColObj X.K Pr.Word where
  f := X.f
  k := R.k
  m := R.m
  T := Pr.T
  Mf := Mu0H W Ch hX
  M := MramH W Ch hX
  incl := ramInclH W Ch hX
  Vr := VrC W Ch hX
  dstar := dstarC W Ch
  overPi := seenC Pr
  Nlam := NlamG W Ch
  lamT := lambdaConstant W
  Nu u := NuC (A.Sv u)
  supp := A.supp
  sg := A.sg
  tau := A.tau
  zLow u := ZiiC W u (cZC A.num.C0) A.num.sc.a A.num.sc.b' (logAvC X A.num) A.num.Sc
  zUp u := ZiiiC W u (cZC A.num.C0) A.num.sc.a A.num.sc.b' (logAvC X A.num) A.num.Sc
  Dstar := DstarC Pr R A.dsig
  Xu := XuC W Ch A.dsig
  xLow := xLowC W A.num
  xUp := xUpC R A.num
  xVar := xVarC R
  Mtil := MtildeH W Ch hX A.sel (mu0 X.F X.E X.K A.Sq) (rPsymF Ch)
theorem Serv.NP_le {u : Pr.Word} (Sv : Serv W Ch u) (w : HeightOneSpectrum (𝓞 X.K)) :
    ∀ φ ∈ Sv.NP w, ∃ ψ ∈ MramL W Ch u, (((prW w : ℕ) : 𝓞 X.K) ^ Sv.tau w) • ψ = φ := by
  rintro φ ⟨-, ψ, hψ, e⟩
  have e' : (((prW w : ℕ) : 𝓞 X.K) ^ Sv.tau w) • ψ = (φ : MfV W Ch u) := e
  have hp' : algebraMap (𝓞 X.K) X.K (((prW w : ℕ) : 𝓞 X.K) ^ Sv.tau w) ≠ 0 := by
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (by exact_mod_cast (prW_prime w).ne_zero)
  have h2 : (algebraMap (𝓞 X.K) X.K (((prW w : ℕ) : 𝓞 X.K) ^ Sv.tau w)) • ψ = (φ : MfV W Ch u) := by
    rw [algebraMap_smul]
    exact e'
  have hmem : ψ ∈ MramV W Ch u := by
    have h3 : (algebraMap (𝓞 X.K) X.K (((prW w : ℕ) : 𝓞 X.K) ^ Sv.tau w)) • ψ ∈ MramV W Ch u := by
      rw [h2]
      exact φ.2
    exact (Submodule.smul_mem_iff _ hp').1 h3
  exact ⟨⟨ψ, hmem⟩, hψ, Subtype.ext e'⟩
theorem NuC_le_ItM (hPr : Pr.Ok) (u : Pr.Word)
    (hN : ∀ w, prW w = Pr.T u → Submodule.IsLattice X.K (NlamG W Ch u w))
    (hP : ∀ w, prW w ∈ A.served → Submodule.IsLattice X.K ((A.Sv u).NP w))
    (hle : ∀ w, prW w = Pr.T u → atW w (NlamG W Ch u w) ≤ atW w (MramL W Ch u))
    (hT : Pr.T u ∉ A.served) (hs : ∀ w, prW w ∈ A.served → w ∈ A.supp) :
    NuC (A.Sv u) ≤ (colObj W Ch hX A).ItM u := by
  refine le_of_atW_le fun w => ?_
  obtain ⟨ϖ, hϖ⟩ := exists_isUnifW w
  have hI : atW w ((colObj W Ch hX A).ItM u) =
      scalW w (algebraMap (𝓞 X.K) X.K ϖ ^ (colObj W Ch hX A).tauExp (plEquiv X.K w)) (MramL W Ch u) :=
    atW_idealPow_smul w hϖ _ _
  refine le_trans ?_ hI.symm.le
  by_cases hsv : prW w ∈ A.served
  · have hne : prW w ≠ Pr.T u := fun h => hT (h ▸ hsv)
    have h1 : (colObj W Ch hX A).tauExp (plEquiv X.K w) = ((eW w * A.tauP (prW w) : ℕ) : ℤ) := by
      rw [(colObj W Ch hX A).tauExp_of_mem (hs w hsv)]
      show ⌊(eW w : ℝ) * A.tau w⌋ = _
      unfold ColArg.tau
      rw [if_pos hsv, ← Nat.cast_mul]
      exact Int.floor_natCast _
    rw [h1, atW_NuC_served hX hPr (A.Sv u) hN hP w hne hsv]
    exact atW_le_prW_pow w hϖ _ ((A.Sv u).NP_le w)
  · have h1 : (colObj W Ch hX A).tauExp (plEquiv X.K w) = 0 := by
      by_cases hm : w ∈ A.supp
      · rw [(colObj W Ch hX A).tauExp_of_mem hm]
        show ⌊(eW w : ℝ) * A.tau w⌋ = 0
        unfold ColArg.tau
        rw [if_neg hsv, mul_zero, Int.floor_zero]
      · exact (colObj W Ch hX A).tauExp_of_not_mem hm
    rw [h1, zpow_zero, scalW_one]
    by_cases hTw : prW w = Pr.T u
    · rw [localization_at_T_eq hX hPr (A.Sv u) hN hP w hTw]
      exact hle w hTw
    · rw [atW_NuC_off hX hPr (A.Sv u) hN hP w hTw hsv]
variable (W Ch) in

structure ColArgOk : Prop where

  np_lat : ∀ u w, prW w ∈ A.served → Submodule.IsLattice X.K ((A.Sv u).NP w)

  supp_served : ∀ w, prW w ∈ A.served → w ∈ A.supp

  served_alt : ∀ u, Pr.T u ∉ A.served

  supp_alt : ∀ u w, prW w = Pr.T u → w ∈ A.supp

  supp_sat : ∀ w ∈ A.supp, ∀ w', prW w' = prW w → w' ∈ A.supp

  dsig_pos : ∀ τ, 0 < A.dsig τ
variable (W Ch) in
open Classical in

def ColArg.minimal (num : ScNum) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sq : Set ℕ) : ColArg W Ch where
  num := num
  served := ∅
  tauP _ := 0
  yM _ _ := ⊥
  supp := Finset.univ.biUnion fun u => (finite_prW (K := X.K) (Pr.T u)).toFinset
  sg _ _ := 0
  sel := sel
  Sq := Sq
variable (W Ch) in

structure ColOpen : Prop where

  nlam_le : ∀ u w, prW w = Pr.T u → atW w (NlamG W Ch u w) ≤ atW w (MramL W Ch u)

  nlam_len : ∀ u w, prW w = Pr.T u →
    ((lenUW w (MramL W Ch u) (NlamG W Ch u w) : ℚ) : ℝ) ≤ (finrank X.K (MfV W Ch u) : ℝ) * lambdaConstant W u

  tum_inj : ∀ u w, prW w = Pr.T u → Function.Injective (TUmR W Ch u w)

  weightConst_nonneg : 0 ≤ A.num.C0

  numbersZ : ∀ u, NumbersC Pr R u A.num.C0 A.num.sc.a A.num.sc.b' (logAvC X A.num) A.num.eta A.num.Sc

  wtWinZ : ∀ u, WtWin W u A.num.C0 A.num.sc.a A.num.sc.b' A.num.Sc

  z5a : ∀ u, SummandSlopeAtDecoratedLattice W Ch u

  z5b : ∀ u, MaxSlopeSummandWithConstant W Ch u A.num.C0

  dualSlope : ∀ u τ, DualSlope X.K (W.lamTrue u 0 τ)

  z4 : ∀ u τ, MaxSlopeNablaBound X.K (kap_succ R) (W.lamTrue u 0 τ)

  log_height_lower_bound : ∀ u, xLowC W A.num ≤ Real.log (XuC W Ch A.dsig u)

  log_height_upper_bound : ∀ u, Real.log (XuC W Ch A.dsig u) ≤ xUpC R A.num

  weylDim : ∀ u τ, WeylDim (W.lamTrue u 0 τ)

  vandVar : ∀ u u' τ, |Real.log (Formalism.LogVandermondeBounds.StandardLattice.vandN (hcSeq W u τ) R.k) - Real.log (Formalism.LogVandermondeBounds.StandardLattice.vandN (hcSeq W u' τ) R.k)| ≤
    (R.k : ℝ) * (1 + Real.log (R.k : ℝ)) + 2
theorem NlamG_of_not_seenC (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) (hw : prW w = Pr.T u)
    (h : ¬ seenC Pr u w) : NlamG W Ch u w = MramL W Ch u :=
  NlamG_of_seenBarC W Ch hPr u w
    ((seenC_or_seenBarC hX hPr u w (by rw [← hw]; exact natCast_prW_mem w)).resolve_left h)
theorem iface_f_pos (hX : X.Ok) : 0 < X.f := by
  rw [Fields.f, hX.card_Tau]
  exact Module.finrank_pos
theorem iface_T_big {a : ℝ} (hS : Sizes Pr W a) (u : Pr.Word) : 4 * X.f ≤ Pr.T u := by
  have h1 := hS.T_big u
  have h2 : 2 ≤ R.N R.m := by
    have := R.m_add_three_le_k
    unfold Ranks.N
    omega
  have h3 : 2 * X.f * 2 ≤ 2 * X.f * R.N R.m := Nat.mul_le_mul_left _ h2
  omega
theorem iface_T_gt (hX : X.Ok) {a : ℝ} (hS : Sizes Pr W a) (u : Pr.Word) : 2 < Pr.T u := by
  have h1 := iface_T_big hS u
  have h2 := iface_f_pos hX
  omega
theorem lambdaConstant_nonneg (h : ∀ u, ∀ τ ∈ W.tops, (0 : ℝ) ≤ (W.aTop u τ : ℝ)) (u : Pr.Word) : 0 ≤ lambdaConstant W u := by
  unfold lambdaConstant
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun τ hτ => ?_)
  have h1 : (0 : ℝ) ≤ (W.aTop u τ : ℝ) := h u τ hτ
  have h2 : (1 : ℝ) ≤ (R.k : ℝ) := by
    have := R.m_add_three_le_k
    exact_mod_cast (show 1 ≤ R.k by omega)
  have h3 : (0 : ℝ) ≤ (W.aTop u τ : ℝ) / (R.k : ℝ) := div_nonneg h1 (by linarith)
  have h4 : (0 : ℝ) ≤ (WtauC W u τ : ℝ) := Nat.cast_nonneg _
  linarith
variable (W Ch) in

def colIface (hPr : Pr.Ok) (hS : Sizes Pr W A.num.sc.a) (hA : ColArgOk W Ch A) (hO : ColOpen W Ch A) :
    ColIface X.K Pr.Word where
  toColObj := colObj W Ch hX A
  cplx := hX.cplxK
  f_pos := iface_f_pos hX
  T_prime := hPr.T_prime
  T_big := iface_T_big hS
  Mf_good := Mu0H_good W Ch hX
  M_good := MramH_good W Ch hX
  incl_inj := ramInclH_injective W Ch hX
  incl_norm := ramInclH_norm W Ch hX
  M_L := MramH_L W Ch hX
  Vr_iso := VrC_isometry W Ch hX
  Vr_fcoord := VrC_fcoord W Ch hX
  rank_full u := by
    show (Fintype.card (Mu0H W Ch hX u).ι : ℝ) = dstarC W Ch u * ((Pr.T u : ℝ) ^ R.k - 1) ^ X.f
    rw [card_Mu0H]
    exact finrank_MfV_eq W Ch hX hPr (hS.g_big 0) u
  dstar_pos := dstarC_pos W Ch hX
  rank_ram u := card_MramH_eq W Ch hX hPr (hS.g_big 0) u (iface_T_gt hX hS u)
  rank_pos u := card_MramH_pos W Ch hX hPr (hS.g_big 0) u (iface_T_gt hX hS u)
  slope_ram u := MramH_mu W Ch hX hPr (hS.g_big 0) u (iface_T_gt hX hS u)
  slopeMax_ram u := MramH_muMax_le W Ch hX hPr (hS.g_big 0) u (iface_T_gt hX hS u)
  Nlam_le := hO.nlam_le
  Nlam_bar u w hw h := congrArg (atW w) (NlamG_of_not_seenC hX hPr u w hw h)
  Nlam_len u w h := by
    show ((lenUW w (MramL W Ch u) (NlamG W Ch u w) : ℚ) : ℝ) ≤ (Fintype.card (Mu0H W Ch hX u).ι : ℝ) * lambdaConstant W u
    rw [card_Mu0H]
    exact hO.nlam_len u w h
  lamT_nonneg := lambdaConstant_nonneg fun u τ hτ =>
    le_trans (le_of_lt (mul_pos (by linarith [A.num.sc.one_lt_alt]) (Real.exp_pos _))) ((hO.wtWinZ u).top τ hτ).1
  Nu_fg u := (NuC_isLattice hX hPr (A.Sv u) (fun w h => NlamG_isLattice hX u w (hO.tum_inj u w h)) (hA.np_lat u)).fg
  Nu_comm u := by
    show ∃ c : 𝓞 X.K, c ≠ 0 ∧ ∀ y ∈ MramL W Ch u, c • y ∈ NuC (A.Sv u)
    have : Module.Finite X.K (MramV W Ch u) := Module.Finite.of_basis (MramH W Ch hX u).b
    exact exists_smul_le_of_lattice (iface_MramL_isLattice hX u).fg
      (NuC_isLattice hX hPr (A.Sv u) (fun w h => NlamG_isLattice hX u w (hO.tum_inj u w h)) (hA.np_lat u))
  Nu_atT u w h := localization_at_T_eq hX hPr (A.Sv u) (fun w h => NlamG_isLattice hX u w (hO.tum_inj u w h)) (hA.np_lat u) w h
  Nu_off u w h := atW_NuC_off hX hPr (A.Sv u) (fun w h => NlamG_isLattice hX u w (hO.tum_inj u w h)) (hA.np_lat u) w
    (fun h1 => h (hA.supp_alt u w h1)) (fun h1 => h (hA.supp_served w h1))
  Nu_le_ItM u := NuC_le_ItM hX A hPr u (fun w h => NlamG_isLattice hX u w (hO.tum_inj u w h)) (hA.np_lat u) (hO.nlam_le u)
    (hA.served_alt u) hA.supp_served
  tau_nonneg w := by
    show 0 ≤ A.tau w
    unfold ColArg.tau
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_refl _
  tau_eq_zero_at_T u w h := by
    show A.tau w = 0
    have h' : prW w = Pr.T u := h
    unfold ColArg.tau
    rw [h', if_neg (hA.served_alt u)]
  supp_alt := hA.supp_alt
  supp_sat := hA.supp_sat
  propZ_low u := ((cZC_spec hO.weightConst_nonneg).2 W Ch hX hPr (hS.g_big 0) u A.num.sc.a A.num.sc.b' (logAvC X A.num) A.num.eta A.num.Sc
    (hO.numbersZ u) (hO.wtWinZ u) (hO.z5a u) (hO.z5b u) (hO.dualSlope u) (hO.z4 u)).1
  propZ_up u := ((cZC_spec hO.weightConst_nonneg).2 W Ch hX hPr (hS.g_big 0) u A.num.sc.a A.num.sc.b' (logAvC X A.num) A.num.eta A.num.Sc
    (hO.numbersZ u) (hO.wtWinZ u) (hO.z5a u) (hO.z5b u) (hO.dualSlope u) (hO.z4 u)).2
  Dstar_pos := DstarC_pos hX hA.dsig_pos
  Xu_pos := XuC_pos W Ch hX hA.dsig_pos
  Xu_pow := XuC_pow W Ch hX hA.dsig_pos
  log_height_lower_bound := hO.log_height_lower_bound
  log_height_upper_bound := hO.log_height_upper_bound
  log_height_variation_bound u u' := by
    have hk : 1 ≤ R.k := by
      have := R.m_add_three_le_k
      omega
    have hD := DstarC_pos (Pr := Pr) (R := R) hX hA.dsig_pos
    have h := variation_col W Ch hX hk u u' (hO.weylDim u) (hO.weylDim u') (DstarC Pr R A.dsig)
      ((R.k : ℝ) * (1 + Real.log (R.k : ℝ)) + 2) hD (hO.vandVar u u')
    show |Real.log (XuC W Ch A.dsig u) - Real.log (XuC W Ch A.dsig u')| ≤ xVarC R
    unfold XuC
    rw [Real.log_rpow (div_pos hD (dstarC_pos W Ch hX u)), Real.log_rpow (div_pos hD (dstarC_pos W Ch hX u'))]
    refine le_trans h (le_of_eq ?_)
    have hk' : (R.k : ℝ) ≠ 0 := by exact_mod_cast (show R.k ≠ 0 by omega)
    unfold xVarC
    field_simp
  Mtil_good := MtildeH_good W Ch hX A.sel _ (rPsymF Ch)
end Conc
section RowSide
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (hX : X.Ok)
structure RowFacts : Prop where
  mtilde_good : ∀ P, (MtildeCSD W Ch sel mu P (mtildeOk W Ch sel mu hX P)).Good 1
  mtilde_rat : ∀ P, (MtildeCSD W Ch sel mu P (mtildeOk W Ch sel mu hX P)).Rat
  mtildeK_good : (MtildeKCSD W Ch sel mu (mtildeKOk W Ch sel mu hX)).Good 1
  mtildeK_rat : (MtildeKCSD W Ch sel mu (mtildeKOk W Ch sel mu hX)).Rat
  mt_good : ∀ P j, (MtCSD W Ch sel mu P j (mtOk W Ch sel mu hX P j)).Good 1
  mt_rat : ∀ P j, (MtCSD W Ch sel mu P j (mtOk W Ch sel mu hX P j)).Rat
  mtK_good : ∀ j, (MtKCSD W Ch sel mu j (mtKOk W Ch sel mu hX j)).Good 1
  mtK_rat : ∀ j, (MtKCSD W Ch sel mu j (mtKOk W Ch sel mu hX j)).Rat
  reference_action_good : (MtildeKCSD W Ch sel mu (mtildeKOk W Ch sel mu hX)).ActGood (g0Act W Ch sel mu (mtildeKOk W Ch sel mu hX))
  reference_action_rational : (MtildeKCSD W Ch sel mu (mtildeKOk W Ch sel mu hX)).ActRat (g0Act W Ch sel mu (mtildeKOk W Ch sel mu hX))
  reference_action_good_levels : ∀ j, (MtKCSD W Ch sel mu j (mtKOk W Ch sel mu hX j)).ActGood (unipotentRightActionOnForms W Ch sel mu j (mtKOk W Ch sel mu hX j))
  reference_action_rational_levels : ∀ j, (MtKCSD W Ch sel mu j (mtKOk W Ch sel mu hX j)).ActRat (unipotentRightActionOnForms W Ch sel mu j (mtKOk W Ch sel mu hX j))

  mtildeH_good : ∀ P, (MtildeH W Ch hX sel mu P).Good
  mtH_good : ∀ P j, (MtH W Ch hX sel mu P j).Good
end RowSide
section Empty
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def colIfaceEmpty (hK : IsTotallyComplex K) (f k m : ℕ) (hf : 0 < f) (Mtil : HLat K) (hM : Mtil.Good) : ColIface K Empty where
  f := f
  k := k
  m := m
  T u := u.elim
  Mf u := u.elim
  M u := u.elim
  incl u := u.elim
  Vr u := u.elim
  dstar u := u.elim
  overPi u := u.elim
  Nlam u := u.elim
  lamT u := u.elim
  Nu u := u.elim
  supp := ∅
  sg u := u.elim
  tau _ := 0
  zLow u := u.elim
  zUp u := u.elim
  Dstar := 1
  Xu u := u.elim
  xLow := 0
  xUp := 0
  xVar := 0
  Mtil := Mtil
  cplx := hK
  f_pos := hf
  T_prime u := u.elim
  T_big u := u.elim
  Mf_good u := u.elim
  M_good u := u.elim
  incl_inj u := u.elim
  incl_norm u := u.elim
  M_L u := u.elim
  Vr_iso u := u.elim
  Vr_fcoord u := u.elim
  rank_full u := u.elim
  dstar_pos u := u.elim
  rank_ram u := u.elim
  rank_pos u := u.elim
  slope_ram u := u.elim
  slopeMax_ram u := u.elim
  Nlam_le u := u.elim
  Nlam_bar u := u.elim
  Nlam_len u := u.elim
  lamT_nonneg u := u.elim
  Nu_fg u := u.elim
  Nu_comm u := u.elim
  Nu_le_ItM u := u.elim
  tau_nonneg _ := le_refl 0
  tau_eq_zero_at_T u := u.elim
  Nu_atT u := u.elim
  Nu_off u := u.elim
  supp_alt u := u.elim
  supp_sat w hw := absurd hw (Finset.notMem_empty w)
  propZ_low u := u.elim
  propZ_up u := u.elim
  Dstar_pos := one_pos
  Xu_pos u := u.elim
  Xu_pow u := u.elim
  log_height_lower_bound u := u.elim
  log_height_upper_bound u := u.elim
  log_height_variation_bound u := u.elim
  Mtil_good := hM
end Empty
end Formalism.L2.Col


