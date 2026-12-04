-- Prove2me | Definitions.hex_56.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandIns
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandIns
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:55:44.086922+00:00
-- url     : https://prove2.me/theorems/564694a3-1159-5757-a17e-bf89292c587a
-- title:
--   Exists Rows Prescribed Unitary Forms Stand Ins
-- statement:
--   Definitions and structural lemmas for Exists Rows Prescribed Unitary Forms Stand Ins, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRowsPrescribedUnitaryFormsStandIns.lean

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Theorems.hex_a7.hex_73.Thm_Formalism_BasicNotions_D7_RRFull_D_eq
import Theorems.hex_b3.hex_d1.Thm_Formalism_BasicNotions_DV_nV_cast
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Mem_Col2_xiDet_one
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Mem.Col2.xiDet_one
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
namespace GlobalTheory.Mem.DfGen
attribute [local instance] GlobalTheory.Mem.Col2.starE
def RamSp {B : Base} (C : Cols B) (u : B.Word) : Type := (C.mem u).A.Mram
instance {B : Base} (C : Cols B) (u : B.Word) : AddCommGroup (RamSp C u) :=
  inferInstanceAs (AddCommGroup (C.mem u).A.Mram)
instance {B : Base} (C : Cols B) (u : B.Word) : Module ℂ (RamSp C u) :=
  inferInstanceAs (Module ℂ (C.mem u).A.Mram)
instance {B : Base} (C : Cols B) (u : B.Word) : FiniteDimensional ℂ (RamSp C u) :=
  haveI := (C.mem u).A.Mu0_fd
  Submodule.finiteDimensional_of_le (S₁ := (C.mem u).A.Mram) (S₂ := (C.mem u).A.Mu0) inf_le_left
def ramEq {B : Base} (C : Cols B) (u : B.Word) : RamSp C u ≃ₗ[ℂ] (C.mem u).A.Mram := LinearEquiv.refl ℂ _
@[reducible] def core {B : Base} (C : Cols B) (h : SpectralModel.ColsPos C) (u : B.Word) :
    InnerProductSpace.Core ℂ (RamSp C u) where
  inner x y := (C.fm u).ipC 0 (ramEq C u x).1 (ramEq C u y).1
  conj_inner_symm x y := (h u).1 _ (ramEq C u x).2.1 _ (ramEq C u y).2.1
  re_inner_nonneg x := by
    by_cases hx : (ramEq C u x).1 = 0
    · simp [hx, MemberForms.ipC]
    · exact ((h u).2 _ (ramEq C u x).2.1 hx).le
  add_left x y z := by simp [MemberForms.ipC, mul_add, Finset.sum_add_distrib]
  smul_left x y r := by
    simp only [MemberForms.ipC, map_smul, Submodule.coe_smul, Pi.smul_apply, LinearMap.map_smulₛₗ,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  definite x hx := by
    by_contra h0
    have h1 : (ramEq C u x).1 ≠ 0 := fun h1 => h0 ((ramEq C u).injective (Subtype.ext (by simpa using h1)))
    have := (h u).2 _ (ramEq C u x).2.1 h1
    rw [show (C.fm u).ipC 0 (ramEq C u x).1 (ramEq C u x).1 = 0 from hx] at this
    simp at this
def stdCongr {a b : ℕ} (h : a = b) : EuclideanSpace ℂ (Fin a) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin b) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr h)
def stdLat (O : Type) [CommRing O] (φ : O →+* ℂ) (a : ℕ) : Rows.OLat O φ (EuclideanSpace ℂ (Fin a)) where
  gen := by classical exact Finset.univ.image (EuclideanSpace.basisFun (Fin a) ℂ).toBasis
  span_top := by
    classical
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (EuclideanSpace.basisFun (Fin a) ℂ).toBasis.span_eq
def sigParB (B : Base) (τ : Tau B.R) (i : ℕ) : ℚ :=
  if h : i < B.R.k - 1 then (B.hc τ).v ⟨i, h⟩
  else if hb : i - (B.R.k - 1) < B.R.m then -(B.hc τ).b ⟨i - (B.R.k - 1), hb⟩ else 0
def eQB (B : Base) (j : ℕ) (τ : Tau B.R) : ℚ :=
  if h : 1 ≤ j ∧ j ≤ B.R.m then (B.hc τ).e ⟨j - 1, by omega⟩ else 0
def aPlusB (B : Base) (j : ℕ) (τ : Tau B.R) (i : ℕ) : ℚ :=
  sigParB B τ i + eQB B j τ - ((B.R.nV : ℚ) - 1 - 2 * (i : ℚ)) / 2 -
    (((B.R.k : ℚ) + j - 1) - ((B.R.m : ℚ) - j)) / 2
def aMinusB (B : Base) (j : ℕ) (τ : Tau B.R) (c : ℕ) : ℚ :=
  (if h : j + c < B.R.m then (B.hc τ).b ⟨j + c, h⟩ else 0) - eQB B j τ - ((B.R.t : ℚ) + 1 + 2 * (c : ℚ)) / 2
theorem eQB_int (B : Base) (j : ℕ) (τ : Tau B.R) : ∃ z : ℤ, eQB B j τ = z := by
  unfold eQB
  split_ifs
  · exact (B.hc τ).e_int _
  · exact ⟨0, by simp⟩
theorem sigParB_int (B : Base) (τ : Tau B.R) (i : ℕ) : ∃ z : ℤ, sigParB B τ i = z := by
  unfold sigParB
  split_ifs
  · exact (B.hc τ).v_int _
  · obtain ⟨z, hz⟩ := (B.hc τ).b_int ⟨i - (B.R.k - 1), by assumption⟩
    exact ⟨-z, by rw [hz]; simp⟩
  · exact ⟨0, by simp⟩
theorem aPlusB_int (B : Base) (j : ℕ) (τ : Tau B.R) (i : ℕ) : ∃ z : ℤ, aPlusB B j τ i = z := by
  obtain ⟨a, ha⟩ := sigParB_int B τ i
  obtain ⟨b, hb⟩ := eQB_int B j τ
  obtain ⟨s, hs⟩ := B.R.t_odd
  refine ⟨a + b - ((B.R.k : ℤ) + j - 1 - 1 - i) - (s + 1), ?_⟩
  unfold aPlusB
  rw [DV.nV_cast, ha, hb, hs]
  push_cast
  ring
theorem aMinusB_int (B : Base) (j : ℕ) (τ : Tau B.R) (c : ℕ) : ∃ z : ℤ, aMinusB B j τ c = z := by
  obtain ⟨b, hb⟩ := eQB_int B j τ
  obtain ⟨s, hs⟩ := B.R.t_odd
  have h1 : ∃ a : ℤ, (if h : j + c < B.R.m then (B.hc τ).b ⟨j + c, h⟩ else 0) = (a : ℚ) := by
    split_ifs
    · exact (B.hc τ).b_int _
    · exact ⟨0, by simp⟩
  obtain ⟨a, ha⟩ := h1
  refine ⟨a - b - (s + 1 + c), ?_⟩
  unfold aMinusB
  rw [ha, hb, hs]
  push_cast
  ring
def kaBigB (B : Base) (j : ℕ) (τ : Tau B.R) (i : Fin (B.R.sigW j).1) : ℤ := (aPlusB_int B j τ i).choose
def kaSmallB (B : Base) (j : ℕ) (τ : Tau B.R) (c : Fin (B.R.sigW j).2) : ℤ := -(aMinusB_int B j τ c).choose
def rowsStd (B : Base) (C : Cols B) (hC : SpectralModel.ColsPos C) (n : C.Tup → ℕ)
    (e0 : ∀ u, (C.mem u).P.Mt ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n C.mu0)))
    (eT : ∀ u a, (C.PTw u a).Mt ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n a)))
    (L : ∀ a, Rows.OLat B.O (B.embLL.comp B.OtoLL) (EuclideanSpace ℂ (Fin (n a))))
    (mt : B.places.Pl → C.Tup) (hmt : ∀ w, mt (B.places.conj w) = mt w) : RowsRest B C :=
  letI nN : ∀ u, NormedAddCommGroup (RamSp C u) := fun u => (core C hC u).toNormedAddCommGroup
  letI nI : ∀ u, InnerProductSpace ℂ (RamSp C u) := fun u => InnerProductSpace.ofCore (core C hC u).toCore
  { muAt := fun _ => C.mu0
    muAt_conj := fun _ => rfl
    muTw := mt
    muTw_conj := hmt
    muAt_or := fun _ => Or.inl rfl
    EE := EuclideanSpace ℂ (Fin 0)
    Drows := 0
    onb := EuclideanSpace.basisFun (Fin 0) ℂ
    Dall := 0
    delp := 0
    delp_le_one := zero_le_one
    D_eq := by simp
    EE0 := EuclideanSpace ℂ (Fin 0)
    D0 := 0
    onb0 := EuclideanSpace.basisFun (Fin 0) ℂ
    FT := Empty
    ft := fun i => i.elim0
    ft0 := fun i => i.elim0
    Amb := fun a => EuclideanSpace ℂ (Fin (n a))
    Mult := fun a j => EuclideanSpace ℂ (Fin (if j = B.R.m then n a else 0))
    multZero := fun _ => stdCongr (if_neg (by have := B.R.two_le_m; omega))
    multTop := fun _ => stdCongr (if_pos rfl)
    io := fun _ _ => 0
    Mtilde := L
    eOp := fun _ => LinearMap.id
    eOp_idem := fun _ => LinearMap.id_comp _
    eOp_sa := fun _ _ _ => rfl
    Mu := RamSp C
    instMu := nN
    instMui := nI
    perCol := fun u a φ F =>
      haveI := Classical.dec (a = C.mu0)
      if h : a = C.mu0 then (C.mem u).P.PtilCol (ramEq C u φ).1 ((e0 u).symm (h ▸ F))
      else (C.PTw u a).PtilCol (C.e0Tw u a (ramEq C u φ).1) ((eT u a).symm F)
    Bu := fun _ _ _ => 0
    ze := fun _ _ => 1
    rowsRest_wordColumnUnit_baseTuple := fun _ => rfl
    Mj := fun _ => EuclideanSpace ℂ (Fin 0)
    MjLat := fun _ => stdLat _ _ _
    kaBig := kaBigB B
    kaSmall := kaSmallB B
    Mt := fun _ _ => EuclideanSpace ℂ (Fin 0)
    MtLat := fun _ _ => stdLat _ _ _
    MtL := fun _ _ => PUnit
    jMt := fun _ _ => 0
    jMt_basis := fun _ _ b => by
      haveI : IsEmpty (Module.Free.ChooseBasisIndex B.LL PUnit) :=
        ⟨fun i => b.ne_zero i (Subsingleton.elim _ _)⟩
      exact ⟨linearIndependent_empty_type, Subsingleton.elim _ _⟩
    MtLat_sub := fun _ _ x _ => ⟨0, Subsingleton.elim _ _⟩
    eMt := fun _ _ => LinearMap.id
    eMt_idem := fun _ _ => LinearMap.id_comp _
    eMt_sa := fun _ _ _ _ => rfl
    eMt_LL := fun _ _ x => ⟨x, rfl⟩
    thetaP := fun _ _ => 0
    isot := fun _ _ => ⊤
    lamP := fun _ _ _ => 0
    Ij := fun _ _ _ => 0
    jw := fun _ _ _ => 0
    etaJ := fun _ _ => 0
    etaJ_nonneg := fun _ _ => le_rfl
    shaLen := GaloisStage.shaTrue B.host
    shaLen_nonneg := GaloisStage.shaTrue_nonneg B.host
    eMu := ramEq C
    eMt0 := e0
    perCol_base_eq_PtilCol := fun u φ F => dif_pos rfl
    Bu_linL := fun _ _ => ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    Bu_linR := fun _ _ => ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    eMtTw := eT
    perCol_tie := fun u a h φ F => dif_neg h
    eMu_isom := fun _ _ _ => rfl }
end GlobalTheory.Mem.DfGen
end


