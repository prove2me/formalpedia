-- Prove2me | Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFactorisationScalarReferenceTupleEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFactorisationScalarReferenceTupleEqOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:21.907421+00:00
-- url     : https://prove2.me/theorems/4b61783c-9d44-5ce9-9039-a5f012b3ee61
-- title:
--   Period Factorisation Scalar Reference Tuple Eq One
-- statement:
--   Definitions and structural lemmas for Period Factorisation Scalar Reference Tuple Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodFactorisationScalarReferenceTupleEqOne.lean

import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Theorems.hex_c6.hex_c4.Thm_Formalism_BasicNotions_Rows_Data_sec_iota
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section
namespace GlobalTheory.Mem.R3.Rw.NumDef
section Gen
variable {R : Ranks} (D : Rows.Data R)
def buSec (u : D.Word) (φ : D.Mu u) (x : D.EE) : ℂ := D.perCol u D.mu0 φ (D.sec D.mu0 x)
def lamTrace (μ : D.Tup) (j : ℕ) (π : D.FT) : ℝ :=
  (LinearMap.trace ℂ (D.Mj j)
    (D.thetaP μ j ∘ₗ D.thetaT μ j ∘ₗ ((D.isot j π).starProjection : D.Mj j →ₗ[ℂ] D.Mj j))).re /
    (Module.finrank ℂ (D.isot j π) : ℝ)
def ZeFact (u : D.Word) (μ : D.Tup) (c : ℂ) : Prop :=
  (∀ (φ : D.Mu u) (F : D.Amb μ), F ∈ D.V0 μ →
    D.perCol u μ φ F = c * buSec D u φ (D.iota μ ((D.Qsp μ).starProjection F))) ∧
  ∃ (φ : D.Mu u) (F : D.Amb μ), F ∈ D.V0 μ ∧ D.perCol u μ φ F ≠ 0
theorem ZeFact.mu0 {D : Rows.Data R} {u : D.Word} {c : ℂ} (h : ZeFact D u D.mu0 c) : c = 1 := by
  obtain ⟨φ, F, hF, hne⟩ := h.2
  have hq : (D.Qsp D.mu0).starProjection F ∈ D.Qsp D.mu0 := (D.Qsp D.mu0).starProjection_apply_mem F
  have e1 := h.1 φ F hF
  have e2 := h.1 φ _ hq.1
  rw [Submodule.starProjection_eq_self_iff.2 hq] at e2
  unfold buSec at e1 e2
  rw [D.sec_iota _ _ hq] at e1 e2
  have hb : D.perCol u D.mu0 φ ((D.Qsp D.mu0).starProjection F) ≠ 0 := fun h0 => hne (by rw [e1, h0, mul_zero])
  exact (mul_eq_right₀ hb).1 e2.symm
open Classical in

def zeVal (u : D.Word) (μ : D.Tup) : D.LLˣ :=
  if μ = D.mu0 then 1 else if h : ∃ z : D.LLˣ, ZeFact D u μ (D.embLL (z : D.LL)) then h.choose else 1
theorem periodFactorisationScalar_referenceTuple_eq_one (u : D.Word) : zeVal D u D.mu0 = 1 := by
  unfold zeVal
  exact if_pos rfl
@[reducible] def modLL (μ : D.Tup) (j : ℕ) : Module (𝓞 D.LL) (D.MtL μ j) :=
  Module.compHom _ (algebraMap (𝓞 D.LL) D.LL)
attribute [local instance] modLL
theorem smulLL (μ : D.Tup) (j : ℕ) (s : 𝓞 D.LL) (x : D.MtL μ j) : s • x = (s : D.LL) • x := rfl
def TjLat (μ : D.Tup) (j : ℕ) : Submodule (𝓞 D.LL) (D.MtL μ j) :=
  Submodule.span (𝓞 D.LL) {x | D.jMt μ j x ∈ D.TjSet μ j}
def TjSpan (μ : D.Tup) (j : ℕ) : Submodule D.LL (D.MtL μ j) := Submodule.span D.LL (TjLat D μ j : Set (D.MtL μ j))
def TjDualLat (μ : D.Tup) (j : ℕ) : Submodule (𝓞 D.LL) (D.MtL μ j) where
  carrier := {x | x ∈ TjSpan D μ j ∧ ∀ a ∈ TjLat D μ j, ∃ c : 𝓞 D.LL,
    inner ℂ (D.jMt μ j a) (D.jMt μ j x) = D.embLL (c : D.LL)}
  add_mem' := by
    rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩
    refine ⟨(TjSpan D μ j).add_mem hx hy, fun a ha => ?_⟩
    obtain ⟨c, hc⟩ := h1 a ha
    obtain ⟨d, hd⟩ := h2 a ha
    exact ⟨c + d, by rw [map_add, inner_add_right, hc, hd]; simp⟩
  zero_mem' := ⟨(TjSpan D μ j).zero_mem, fun a _ => ⟨0, by simp⟩⟩
  smul_mem' := by
    rintro s x ⟨hx, h1⟩
    refine ⟨by rw [smulLL]; exact (TjSpan D μ j).smul_mem _ hx, fun a ha => ?_⟩
    obtain ⟨c, hc⟩ := h1 a ha
    exact ⟨s * c, by rw [smulLL, LinearMap.map_smulₛₗ, inner_smul_right, hc]; simp⟩
def jwLat (μ : D.Tup) (j : ℕ) (p : Ideal (𝓞 D.LL)) [p.IsPrime] : ℤ :=
  Formalism.HermitianLatticesTheory.lidx p (TjLat D μ j) (TjDualLat D μ j)
end Gen
end GlobalTheory.Mem.R3.Rw.NumDef
namespace GlobalTheory.Mem.R3.Rw.NumDef
section Can
variable {R : Ranks} (Dd : Rows.Data R)
@[reducible] def modMj (j : ℕ) : Module (𝓞 Dd.LL) (Dd.Mj j) :=
  Module.compHom _ (Dd.embLL.comp (algebraMap (𝓞 Dd.LL) Dd.LL))
attribute [local instance] modMj
theorem smulMj (j : ℕ) (s : 𝓞 Dd.LL) (z : Dd.Mj j) : s • z = Dd.embLL (s : Dd.LL) • z := rfl
def latCan (j : ℕ) : Submodule (𝓞 Dd.LL) (Dd.Mj j) where
  carrier := {z | ∃ c : Dd.Mj j → 𝓞 Dd.LL, z = ∑ v ∈ (Dd.MjLat j).gen, Dd.embLL ((c v : 𝓞 Dd.LL) : Dd.LL) • v}
  add_mem' := by
    rintro a b ⟨c, rfl⟩ ⟨d, rfl⟩
    refine ⟨c + d, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [add_smul]
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro s a ⟨c, rfl⟩
    refine ⟨fun v => s * c v, ?_⟩
    rw [smulMj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_smul]
    simp
def rngSet (j : ℕ) : Set (Dd.Mj j) := {z | ∃ a : Dd.Mj j → Dd.LL, z = ∑ v ∈ (Dd.MjLat j).gen, Dd.embLL (a v) • v}
attribute [local instance] modLL
def thCan (μ : Dd.Tup) (j : ℕ) : Submodule (𝓞 Dd.LL) (Dd.Mj j) where
  carrier := {z | z ∈ rngSet Dd j ∧ ∃ x ∈ TjLat Dd μ j, z = Dd.thetaP μ j (Dd.jMt μ j x)}
  add_mem' := by
    rintro a b ⟨⟨c, rfl⟩, x, hx, hxa⟩ ⟨⟨d, rfl⟩, y, hy, hyb⟩
    refine ⟨⟨c + d, ?_⟩, x + y, (TjLat Dd μ j).add_mem hx hy, ?_⟩
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [add_smul]
    · rw [map_add, map_add, ← hxa, ← hyb]
  zero_mem' := ⟨⟨0, by simp⟩, 0, (TjLat Dd μ j).zero_mem, by simp⟩
  smul_mem' := by
    rintro s a ⟨⟨c, rfl⟩, x, hx, hxa⟩
    refine ⟨⟨fun v => (s : Dd.LL) * c v, ?_⟩, s • x, (TjLat Dd μ j).smul_mem s hx, ?_⟩
    · rw [smulMj, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_smul, map_mul]
    · rw [smulLL, LinearMap.map_smulₛₗ, LinearMap.map_smul, ← hxa, smulMj]
def ijCan (μ : Dd.Tup) (j : ℕ) (p : Ideal (𝓞 Dd.LL)) [p.IsPrime] : ℤ :=
  Formalism.HermitianLatticesTheory.lidx p (latCan Dd j) (thCan Dd μ j)
end Can
end GlobalTheory.Mem.R3.Rw.NumDef
namespace GlobalTheory.Mem.R3.Rw.NumDef
section Lidx
variable {R W W' : Type*} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
end Lidx
section Tr
attribute [local instance] modMj modLL
variable (D : D7) (X : DivX D)
def jMO (j : ℕ) : (X.MjH j).V →ₗ[𝓞 D.what₂.LL] D.what₂.Mj j where
  toFun := X.jM j
  map_add' := map_add _
  map_smul' s x := by
    rw [← algebraMap_smul D.what₂.LL s x, LinearMap.map_smulₛₗ]
    rfl
end Tr
end GlobalTheory.Mem.R3.Rw.NumDef
namespace GlobalTheory.Mem.R3.Rw.NumDef
variable {B : Base} {C : Cols B} {G : Type} [Group G]
def nums0 (p : PkB B C G) (W₀ : RowsRest B C) : Nums p W₀ where
  Bu := fun _ _ _ => 0
  linL := fun _ _ => ⟨fun _ _ => (add_zero 0).symm, fun _ _ => (smul_zero _).symm⟩
  linR := fun _ _ => ⟨fun _ _ => (add_zero 0).symm, fun _ _ => (smul_zero _).symm⟩
  ze := fun _ _ => 1
  rowsRest_wordColumnUnit_baseTuple := fun _ => rfl
  lamP := fun _ _ _ => 0
  Ij := fun _ _ _ => 0
  jw := fun _ _ _ => 0
abbrev data0 (p : PkB B C G) (e : PerD p) (W₀ : RowsRest B C) : Rows.Data B.R :=
  (p.what₂ e W₀ (nums0 p W₀) (fun _ _ => 0) (fun _ _ => le_refl 0)).what₂
theorem periodAgainstColumnForm_referenceTuple_eq (p : PkB B C G) (e : PerD p) (W₀ : RowsRest B C) (u : B.Word) (φ : W₀.Mu u)
    (F : (p.sA true C.mu0).A.T) :
    perOf p e W₀ u C.mu0 φ F = (C.mem u).P.PtilCol ((W₀.eMu u φ : (C.mem u).A.Mram) :
      (C.mem u).C.cls 0 → (C.mem u).C.Y 0 → ℂ) ((e.e0 u).symm F) := by
  unfold perOf
  rw [dif_pos rfl]
  rfl
theorem perOf_linL (p : PkB B C G) (e : PerD p) (W₀ : RowsRest B C) (u : B.Word) (F : (p.sA true C.mu0).A.T) :
    IsLinearMap ℂ (fun φ : W₀.Mu u => perOf p e W₀ u C.mu0 φ F) := by
  constructor
  · intro φ ψ
    simp only [periodAgainstColumnForm_referenceTuple_eq, PeriodMap.PtilCol, PeriodMap.Ptil, map_add, Submodule.coe_add,
      Formalism.BasicNotions.Examples₂.NZ.col_add, LinearMap.add_apply]
  · intro s φ
    simp only [periodAgainstColumnForm_referenceTuple_eq, PeriodMap.PtilCol, PeriodMap.Ptil, map_smul, Submodule.coe_smul,
      Formalism.BasicNotions.Examples₂.NZ.col_smul, LinearMap.smul_apply]
theorem perOf_linR (p : PkB B C G) (e : PerD p) (W₀ : RowsRest B C) (u : B.Word) (φ : W₀.Mu u) :
    IsLinearMap ℂ (fun F : (p.sA true C.mu0).A.T => perOf p e W₀ u C.mu0 φ F) := by
  constructor
  · intro F F'
    simp only [periodAgainstColumnForm_referenceTuple_eq, PeriodMap.PtilCol, PeriodMap.Ptil, map_add]
  · intro s F
    simp only [periodAgainstColumnForm_referenceTuple_eq, PeriodMap.PtilCol, PeriodMap.Ptil, map_smul]
def numsOf (p : PkB B C G) (e : PerD p) (W₀ : RowsRest B C) : Nums p W₀ where
  Bu := buSec (data0 p e W₀)
  linL := fun u F => perOf_linL p e W₀ u _
  linR := fun u φ => by
    have h := perOf_linR p e W₀ u φ
    exact ⟨fun x y => (congrArg (perOf p e W₀ u C.mu0 φ) (((data0 p e W₀).sec C.mu0).map_add x y)).trans (h.map_add _ _),
      fun s x => (congrArg (perOf p e W₀ u C.mu0 φ) (((data0 p e W₀).sec C.mu0).map_smul s x)).trans (h.map_smul _ _)⟩
  ze := zeVal (data0 p e W₀)
  rowsRest_wordColumnUnit_baseTuple := periodFactorisationScalar_referenceTuple_eq_one (data0 p e W₀)
  lamP := lamTrace (data0 p e W₀)
  Ij := fun μ j w => @ijCan _ (data0 p e W₀) μ j (w : HeightOneSpectrum (𝓞 B.LL)).asIdeal (HeightOneSpectrum.isPrime _)
  jw := fun μ j w => @jwLat _ (data0 p e W₀) μ j (w : HeightOneSpectrum (𝓞 B.LL)).asIdeal (HeightOneSpectrum.isPrime _)
end GlobalTheory.Mem.R3.Rw.NumDef
namespace GlobalTheory.Mem.R3.Rw
end GlobalTheory.Mem.R3.Rw


