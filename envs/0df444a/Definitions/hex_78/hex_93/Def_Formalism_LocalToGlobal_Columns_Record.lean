-- Prove2me | Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
-- name    : Formalism_LocalToGlobal_Columns_Record
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:42:42.159789+00:00
-- url     : https://prove2.me/theorems/7893e0cf-9af2-5e66-b0e9-05730d786f0c
-- title:
--   Record
-- statement:
--   Definitions and structural lemmas for Record, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Record.lean

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_5f.hex_a1.Thm_Formalism_L2_Col_BvLat_smul
import Theorems.hex_ee.hex_c6.Thm_Formalism_L2_Col_CharT_Ok_psiC_ne
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_00.hex_4e.Thm_Formalism_L2_Col_CoordAt_of_smul_mem
import Theorems.hex_e6.hex_79.Thm_Formalism_L2_Col_DecoSet_dia_smul
import Theorems.hex_ca.hex_fd.Thm_Formalism_L2_Col_DecoSet_dia_smul_def
import Theorems.hex_9d.hex_66.Thm_Formalism_L2_Col_DecoSet_tilH_smul
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1
import Theorems.hex_94.hex_1c.Thm_Formalism_L2_Col_Deco_Lsh_dia
import Theorems.hex_6a.hex_26.Thm_Formalism_L2_Col_Deco_Ok_L_lattice
import Theorems.hex_71.hex_81.Thm_Formalism_L2_Col_Deco_Ok_L_le_Lsh
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_3d.hex_2f.Thm_Formalism_L2_Col_Deco_Ok_exists_dualBasis
import Theorems.hex_10.hex_ba.Thm_Formalism_L2_Col_Deco_Ok_mem_L
import Theorems.hex_2e.hex_66.Thm_Formalism_L2_Col_Deco_Ok_smul_mem_kerAt
import Theorems.hex_33.hex_f4.Thm_Formalism_L2_Col_Fields_Ok_nonempty_Tau
import Theorems.hex_02.hex_98.Thm_Formalism_L2_Col_FunAt_of_smul_mem
import Theorems.hex_e3.hex_fc.Thm_Formalism_L2_Col_FunAt_sum
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_15.hex_e8.Thm_Formalism_L2_Col_GSD_Rat_maj_eq
import Theorems.hex_11.hex_f1.Thm_Formalism_L2_Col_GSD_Rat_posH
import Theorems.hex_21.hex_50.Thm_Formalism_L2_Col_GSD_evRep_injective
import Theorems.hex_80.hex_e5.Thm_Formalism_L2_Col_GSD_intDel_isLattice
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_50.hex_94.Thm_Formalism_L2_Col_LinOn_sum
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_3b.hex_bc.Thm_Formalism_L2_Col_dGamAut_pos
import Theorems.hex_3e.hex_94.Thm_Formalism_L2_Col_diamond_action_apply
import Theorems.hex_e7.hex_0f.Thm_Formalism_L2_Col_evV_linearIndependent
import Theorems.hex_ea.hex_b6.Thm_Formalism_L2_Col_evV_rhoVr_tr
import Theorems.hex_ed.hex_e6.Thm_Formalism_L2_Col_exists_coordAt
import Theorems.hex_ae.hex_e6.Thm_Formalism_L2_Col_formGSD_rat
import Theorems.hex_f3.hex_08.Thm_Formalism_L2_Col_formGSD_stab_dvd_dGamAut
import Theorems.hex_e6.hex_ae.Thm_Formalism_L2_Col_formGSD_stab_inj
import Theorems.hex_29.hex_d7.Thm_Formalism_L2_Col_inv_smul_mem
import Theorems.hex_74.hex_9a.Thm_Formalism_L2_Col_ipFr_evV
import Theorems.hex_87.hex_fc.Thm_Formalism_L2_Col_roundPk_del
import Theorems.hex_00.hex_df.Thm_Formalism_L2_Col_roundPk_inv
import Theorems.hex_4b.hex_6e.Thm_Formalism_L2_Col_roundPk_nab
import Theorems.hex_11.hex_db.Thm_Formalism_L2_Col_roundPk_ratP
import Theorems.hex_01.hex_55.Thm_Formalism_L2_Col_tauOfC_bijective
import Theorems.hex_85.hex_bd.Thm_Formalism_L2_DIV_CSD_DGam_pos
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_fa.hex_30.Thm_Formalism_L2_DIV_dualFrameLattice_holds
import Theorems.hex_97.hex_59.Thm_Formalism_L2_DIV_nablaDeltaLattice_holds
import Theorems.hex_b6.hex_fa.Thm_Formalism_L2_DIV_tauLatticeLattice_holds
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
theorem rec_li_semilin {K V M ι κ : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M]
    (σ : K →+* ℂ) (e : V →ₛₗ[σ] M) (b : Basis ι K V) (hb : LinearIndependent ℂ fun i => e (b i))
    (v : κ → V) (hv : LinearIndependent K v) : LinearIndependent ℂ fun a => e (v a) := by
  classical
  let _ : Algebra K ℂ := σ.toAlgebra
  let L : TensorProduct K ℂ V →ₗ[ℂ] M := (b.baseChange ℂ).constr ℂ fun i => e (b i)
  have hLb : ∀ i, L ((1 : ℂ) ⊗ₜ[K] b i) = e (b i) := by
    intro i
    rw [← Basis.baseChange_apply]
    exact Basis.constr_basis _ _ _ _
  have hL : ∀ x : V, L ((1 : ℂ) ⊗ₜ[K] x) = e x := by
    intro x
    conv_lhs => rw [← b.linearCombination_repr x]
    conv_rhs => rw [← b.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smulₛₗ, TensorProduct.tmul_smul, ← algebraMap_smul ℂ (b.repr x i), map_smul, hLb]
    rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Basis.constr_apply] at hx
    have h0 := linearIndependent_iff.1 hb ((b.baseChange ℂ).repr x) (by rw [Finsupp.linearCombination_apply]; exact hx)
    exact (b.baseChange ℂ).repr.map_eq_zero_iff.1 h0
  let I : Set V := hv.linearIndepOn_id.extend (Set.subset_univ _)
  let b2 : Basis I K V := .extend hv.linearIndepOn_id
  let v' (a : κ) : I := ⟨v a, hv.linearIndepOn_id.subset_extend _ <| Set.mem_range_self a⟩
  have hinj' : Function.Injective v' := fun i j hij => hv.injective (congrArg Subtype.val hij)
  have h2 : LinearIndependent ℂ fun a => (1 : ℂ) ⊗ₜ[K] v a := by
    have : (fun a => (1 : ℂ) ⊗ₜ[K] v a) = (b2.baseChange ℂ) ∘ v' := by
      funext a
      simp [b2, v', Basis.baseChange_apply, Basis.extend]
    rw [this]
    exact (b2.baseChange ℂ).linearIndependent.comp _ hinj'
  have h3 := h2.map' L (LinearMap.ker_eq_bot.2 hinj)
  have : (L ∘ fun a => (1 : ℂ) ⊗ₜ[K] v a) = fun a => e (v a) := by
    funext a; exact hL _
  rw [this] at h3
  exact h3
namespace GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K]
structure Ev (S : GSD K) (σ : K →+* ℂ) where

  Y : Type

  ev : S.V →ₛₗ[σ] (Y → ℂ)
  li : LinearIndependent ℂ fun i => ev (S.bV i)

  ip : (Y → ℂ) →ₗ⋆[ℂ] (Y → ℂ) →ₗ[ℂ] ℂ
  ip_ev : ∀ x y, ip (ev x) (ev y) = σ (S.pair x y)

  tr : S.G →* ((Y → ℂ) ≃ₗ[ℂ] (Y → ℂ))
  tr_ev : ∀ g x, tr g (ev x) = ev (S.ρ g x)
namespace Ev
variable {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
def evCl : (S.Cl → S.V) →ₛₗ[σ] (S.Cl → E.Y → ℂ) where
  toFun f := fun c => E.ev (f c)
  map_add' f g := by funext c; exact map_add E.ev _ _
  map_smul' a f := by funext c; exact LinearMap.map_smulₛₗ E.ev _ _
def emb : S.EqFun →ₛₗ[σ] (S.Cl → E.Y → ℂ) where
  toFun φ := fun c => E.ev ((φ : S.D → S.V) (S.outSec.rep c))
  map_add' φ ψ := by funext c; exact map_add E.ev _ _
  map_smul' a φ := by funext c; exact LinearMap.map_smulₛₗ E.ev _ _
theorem emb_apply (φ : S.EqFun) (c : S.Cl) : E.emb φ c = E.ev ((φ : S.D → S.V) (S.outSec.rep c)) := rfl
def trPt (d : S.D) : (E.Y → ℂ) ≃ₗ[ℂ] (E.Y → ℂ) := E.tr (S.outSec.mv d)
def atPt (d : S.D) (F : S.Cl → E.Y → ℂ) : E.Y → ℂ := E.trPt d (F (S.cls d))
theorem atPt_emb (φ : S.EqFun) (d : S.D) : E.atPt d (E.emb φ) = E.ev ((φ : S.D → S.V) d) := by
  show E.tr (S.outSec.mv d) (E.ev ((φ : S.D → S.V) (S.outSec.rep (S.cls d)))) = _
  rw [E.tr_ev, ← φ.2, S.outSec.mv_smul]
theorem atPt_eq (hf : S.Free) (F : S.Cl → E.Y → ℂ) (d : S.D) (c : S.Cl) (g : S.G) (h : g • S.outSec.rep c = d) :
    E.atPt d F = E.tr g (F c) := by
  have hc : S.cls d = c := by rw [← h, S.cls_smul, S.outSec.spec]
  have h1 : S.outSec.mv d • S.outSec.rep c = d := by
    have h0 := S.outSec.mv_smul d
    rwa [hc] at h0
  have h2 : (g⁻¹ * S.outSec.mv d) • S.outSec.rep c = S.outSec.rep c := by
    rw [mul_smul, h1, ← h, inv_smul_smul]
  have hm : S.outSec.mv d = g := (inv_mul_eq_one.mp (hf _ _ h2)).symm
  show E.tr (S.outSec.mv d) (F (S.cls d)) = _
  rw [hm, hc]
def opOn (δ : S.D → S.D) : (S.Cl → E.Y → ℂ) →ₗ[ℂ] (S.Cl → E.Y → ℂ) where
  toFun F := fun c => E.atPt (δ (S.outSec.rep c)) F
  map_add' F G := by funext c; exact map_add (E.trPt _) _ _
  map_smul' a F := by funext c; exact map_smul (E.trPt _) _ _
theorem opOn_emb (δ : S.D → S.D) (φ : S.EqFun) (c : S.Cl) :
    E.opOn δ (E.emb φ) c = E.ev ((φ : S.D → S.V) (δ (S.outSec.rep c))) := E.atPt_emb φ _
theorem opOn_id (hf : S.Free) : E.opOn (fun d => d) = LinearMap.id := by
  apply LinearMap.ext
  intro F
  funext c
  show E.atPt (S.outSec.rep c) F = F c
  rw [E.atPt_eq hf F (S.outSec.rep c) c 1 (one_smul _ _), map_one]
  all_goals first | rfl | simp
theorem opOn_comp (hf : S.Free) (δ δ' : S.D → S.D) (hδ' : ∀ (g : S.G) (d : S.D), δ' (g • d) = g • δ' d) :
    E.opOn δ ∘ₗ E.opOn δ' = E.opOn fun d => δ' (δ d) := by
  have key : ∀ (g : S.G) (x : S.D) (F : S.Cl → E.Y → ℂ), E.atPt (g • x) F = E.tr g (E.atPt x F) := by
    intro g x F
    have h1 : (g * S.outSec.mv x) • S.outSec.rep (S.cls x) = g • x := by
      rw [mul_smul, S.outSec.mv_smul]
    rw [E.atPt_eq hf F (g • x) (S.cls x) _ h1, map_mul]
    all_goals first | rfl | simp [GSD.Ev.atPt, GSD.Ev.trPt]
  apply LinearMap.ext
  intro F
  funext c
  show E.atPt (δ (S.outSec.rep c)) (E.opOn δ' F) = E.atPt (δ' (δ (S.outSec.rep c))) F
  have hx := S.outSec.mv_smul (δ (S.outSec.rep c))
  conv_rhs => rw [← hx, hδ', key]
  rfl
def lin : (S.ιV → ℂ) →ₗ[ℂ] (E.Y → ℂ) := Fintype.linearCombination ℂ fun i => E.ev (S.bV i)
theorem ev_eq_lin (x : S.V) : E.ev x = E.lin fun i => σ (S.bV.repr x i) := by
  conv_lhs => rw [← S.bV.sum_repr x]
  rw [map_sum]
  simp only [LinearMap.map_smulₛₗ, lin, Fintype.linearCombination_apply]
theorem lin_ker : LinearMap.ker E.lin = ⊥ := by
  first
  | exact Fintype.linearIndependent_iff_ker.mp E.li
  | exact LinearMap.ker_eq_bot.mpr E.li.fintypeLinearCombination_injective
  | exact LinearMap.ker_eq_bot.mpr (Fintype.linearIndependent_iff_injective.mp E.li)
def gram : Matrix S.ιV S.ιV ℂ := Matrix.of fun i j => E.ip (E.ev (S.bV i)) (E.ev (S.bV j))
def ipB : (E.Y → ℂ) →ₗ[ℂ] (S.ιV → ℂ) := LinearMap.pi fun j => E.ip (E.ev (S.bV j))
theorem ipB_lin (z : S.ιV → ℂ) : E.ipB (E.lin z) = E.gram *ᵥ z := by
  funext j
  first
  | (simp only [ipB, lin, gram, LinearMap.pi_apply, Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
     exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
  | simp [ipB, lin, gram, Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, mul_comm]
open Classical in

def co : (E.Y → ℂ) →ₗ[ℂ] (S.ιV → ℂ) :=
  if IsUnit E.gram.det then Matrix.toLin' E.gram⁻¹ ∘ₗ E.ipB
  else (E.lin.exists_leftInverse_of_injective E.lin_ker).choose
theorem co_lin (z : S.ιV → ℂ) : E.co (E.lin z) = z := by
  unfold co
  split_ifs with h
  · rw [LinearMap.comp_apply, ipB_lin, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h,
      Matrix.one_mulVec]
  · exact LinearMap.congr_fun (E.lin.exists_leftInverse_of_injective E.lin_ker).choose_spec z
def extend {M : Type} [AddCommGroup M] [Module ℂ M] (ℓ : S.V →ₛₗ[σ] M) : (E.Y → ℂ) →ₗ[ℂ] M :=
  (Fintype.linearCombination ℂ fun i => ℓ (S.bV i)) ∘ₗ E.co
def sharp (ℓ : S.V →ₛₗ[σ] ℂ) : E.Y → ℂ :=
  ∑ j, starRingEnd ℂ (∑ i, ℓ (S.bV i) * E.gram⁻¹ i j) • E.ev (S.bV j)
theorem extend_ev {M : Type} [AddCommGroup M] [Module ℂ M] (ℓ : S.V →ₛₗ[σ] M) (x : S.V) : E.extend ℓ (E.ev x) = ℓ x := by
  simp only [extend, LinearMap.comp_apply]
  rw [E.ev_eq_lin x, E.co_lin, Fintype.linearCombination_apply]
  conv_rhs => rw [← S.bV.sum_repr x]
  rw [map_sum]
  simp only [LinearMap.map_smulₛₗ]
def ipCl (h : S.Ok) : (S.Cl → E.Y → ℂ) →ₗ⋆[ℂ] (S.Cl → E.Y → ℂ) →ₗ[ℂ] ℂ :=
  letI := h.fintypeCl
  ∑ c : S.Cl, ((Nat.card (MulAction.stabilizer S.G (S.outSec.rep c)) : ℕ) : ℂ)⁻¹ •
    ((E.ip.comp (LinearMap.proj c)).compl₂ (LinearMap.proj c))
theorem ipCl_apply (h : S.Ok) (F G : S.Cl → E.Y → ℂ) :
    E.ipCl h F G = (letI := h.fintypeCl
      ∑ c : S.Cl, ((Nat.card (MulAction.stabilizer S.G (S.outSec.rep c)) : ℕ) : ℂ)⁻¹ * E.ip (F c) (G c)) := by
  first
  | simp [ipCl, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₂_apply, smul_eq_mul]
  | rfl
def Fi : Submodule ℂ (S.Cl → E.Y → ℂ) := Submodule.span ℂ (Set.range E.emb)
theorem emb_li (h : S.Ok) {κ : Type} (v : κ → S.EqFun) (hv : LinearIndependent K v) :
    LinearIndependent ℂ fun a => E.emb (v a) := by
  classical
  let _ : Fintype S.Cl := h.fintypeCl
  let Bb : Basis (Σ _ : S.Cl, S.ιV) K (S.Cl → S.V) := Pi.basis fun _ => S.bV
  have h1 : LinearIndependent ℂ fun i => E.evCl (Bb i) := by
    have e : (fun i => E.evCl (Bb i)) = fun ji : (Σ _ : S.Cl, S.ιV) => Pi.single ji.1 (E.ev (S.bV ji.2)) := by
      funext ⟨c, i⟩
      funext c'
      simp only [Bb, Pi.basis_apply, evCl, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hc : c' = c
      · subst hc; simp
      · simp [Pi.single_eq_of_ne hc]
    rw [e]
    exact Pi.linearIndependent_single (fun _ i => E.ev (S.bV i)) fun _ => E.li
  exact rec_li_semilin σ E.evCl Bb h1 (fun a => S.evRep h (v a))
    (hv.map' (S.evRep h) (LinearMap.ker_eq_bot.2 (S.evRep_injective h)))
theorem span_basis {ι : Type} [Fintype ι] (b : Basis ι K S.EqFun) :
    Submodule.span ℂ (Set.range fun a => E.emb (b a)) = E.Fi := by
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨b a, rfl⟩)
  · show Submodule.span ℂ (Set.range E.emb) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨φ, rfl⟩
    rw [← b.sum_repr φ, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
end Ev
theorem pairAt_mk (S : GSD K) (σ : K →+* ℂ) (hσ : ∀ x : K, σ (star x) = starRingEnd ℂ (σ x)) :
    (∀ x y, S.pairAt (InfinitePlace.mk σ) x y = σ (S.pair x y)) ∨
      (∀ x y, S.pairAt (InfinitePlace.mk σ) x y = starRingEnd ℂ (σ (S.pair x y))) := by
  have key : ∀ x y : S.V, σ (S.pair x y) =
      ∑ i, ∑ j, starRingEnd ℂ (σ (S.bV.repr x i)) * σ (S.gramV i j) * σ (S.bV.repr y j) := by
    intro x y
    conv_lhs => rw [← S.bV.sum_repr x, ← S.bV.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : σ ((starRingEnd K) (S.bV.repr x i)) = starRingEnd ℂ (σ (S.bV.repr x i)) := hσ _
    rw [h1, RingHom.id_apply]
    simp only [gramV, Matrix.of_apply]
    ring
  rcases InfinitePlace.embedding_mk_eq σ with h | h
  · left
    intro x y
    rw [key, pairAt, h]
  · right
    intro x y
    rw [key, pairAt, h]
    simp only [map_sum, map_mul, ComplexEmbedding.conjugate_coe_eq]
theorem Ev.norm_eq {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ) (h : S.Ok) (R : S.Rat)
    (hσ : ∀ x : K, σ (star x) = starRingEnd ℂ (σ x)) (φ : S.EqFun) :
    (majAt (S.hB h) (stdFrame (S.hGram h)) (InfinitePlace.mk σ) φ φ).re =
      (letI := h.fintypeCl
       ∑ c : S.Cl, ((Nat.card (MulAction.stabilizer S.G (S.outSec.rep c)) : ℕ) : ℂ)⁻¹ *
        E.ip (E.emb φ c) (E.emb φ c)).re := by
  let _ := h.fintypeCl
  rw [R.maj_eq h]
  have hw : ∀ c : S.Cl, (((S.toCSD h).wt c : ℕ) : ℂ) =
      ((Nat.card (MulAction.stabilizer S.G (S.outSec.rep c)) : ℕ) : ℂ) := by
    intro c
    congr 1
    exact (@Nat.card_eq_fintype_card _ (h.fintypeStab (S.outSec.rep c))).symm
  unfold ipAt
  simp only [hw, Ev.emb_apply, E.ip_ev]
  rcases S.pairAt_mk σ hσ with hp | hp
  · simp only [hp]
  · simp only [hp]
    rw [← Complex.conj_re]
    congr 1
    simp only [map_sum, map_mul, map_inv₀, map_natCast, Complex.conj_conj]
end GSD
namespace GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
def evAt {ι : Type} (pts : ι → S.D) : (S.Cl → E.Y → ℂ) →ₗ[ℂ] (ι → E.Y → ℂ) :=
  LinearMap.pi fun i => (E.trPt (pts i)).toLinearMap ∘ₗ LinearMap.proj (S.cls (pts i))
def perCl (h : S.Ok) {ι : Type} [Fintype ι] (ℓ : S.Cl → ι → (S.V →ₛₗ[σ] ℂ)) :
    (S.Cl → E.Y → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ :=
  letI := h.fintypeCl
  LinearMap.mk₂ ℂ (fun F z => ∑ c : S.Cl,
      ((Nat.card (MulAction.stabilizer S.G (S.outSec.rep c)) : ℕ) : ℂ)⁻¹ * ∑ a, z a * E.extend (ℓ c a) (F c))
    (fun F F' z => by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib])
    (fun a F z => by
      simp only [Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      ring)
    (fun F z z' => by simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
    (fun a F z => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      ring)
theorem norm_ipCl (h : S.Ok) (R : S.Rat) (hσ : ∀ x : K, σ (star x) = starRingEnd ℂ (σ x)) (φ : S.EqFun) :
    (majAt (S.hB h) (stdFrame (S.hGram h)) (InfinitePlace.mk σ) φ φ).re = (E.ipCl h (E.emb φ) (E.emb φ)).re := by
  rw [ipCl_apply]
  exact E.norm_eq h R hσ φ
end GSD.Ev
section Fr
variable {X : Fields} {n : ℕ}
abbrev FrS (X : Fields) (σ₀ : X.K →+* ℂ) (n : ℕ) : Type :=
  Frames (gramC (1 : Matrix (Fin n) (Fin n) X.E) (embAt σ₀ X.emb))
def frMul (σ₀ : X.K →+* ℂ) (γ : GL (Fin n) X.E) (y : FrS X σ₀ n) : FrS X σ₀ n :=
  ⟨fun τ => atInf (embAt σ₀ X.emb) (γ : Matrix (Fin n) (Fin n) X.E) τ * y.1 τ, fun τ => by
    rw [Matrix.det_mul]
    exact (Matrix.isUnits_det_units (Matrix.GeneralLinearGroup.map (embAt σ₀ X.emb τ) γ)).mul (y.2 τ)⟩
theorem frMul_mul (σ₀ : X.K →+* ℂ) (γ γ' : GL (Fin n) X.E) (y : FrS X σ₀ n) :
    frMul σ₀ (γ * γ') y = frMul σ₀ γ (frMul σ₀ γ' y) := by
  apply Subtype.ext
  funext τ
  simp only [frMul, atInf, Units.val_mul, Matrix.map_mul, mul_assoc]
theorem frMul_one (σ₀ : X.K →+* ℂ) (y : FrS X σ₀ n) : frMul σ₀ (1 : GL (Fin n) X.E) y = y := by
  apply Subtype.ext
  funext τ
  simp [frMul, atInf]
def frEquiv (σ₀ : X.K →+* ℂ) (γ : GL (Fin n) X.E) : FrS X σ₀ n ≃ FrS X σ₀ n where
  toFun := frMul σ₀ γ
  invFun := frMul σ₀ γ⁻¹
  left_inv y := by rw [← frMul_mul, inv_mul_cancel, frMul_one]
  right_inv y := by rw [← frMul_mul, mul_inv_cancel, frMul_one]
def frSub (σ₀ : X.K →+* ℂ) (γ : GL (Fin n) X.E) : (FrS X σ₀ n → ℂ) ≃ₗ[ℂ] (FrS X σ₀ n → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ (frEquiv σ₀ γ⁻¹)
variable {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
def roundEv (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
    (lam : X.Tau → DomWeight n) (L : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG) :
    (formGSD (roundPk X lam L) Λ).Ev σ₀ where
  Y := FrS X σ₀ n
  ev := evV X.emb 1 lam σ₀
  li := evV_linearIndependent X.emb 1 lam σ₀ (stdFrC _) _ (bVV X.K lam).linearIndependent
  ip := ipFr _ lam (stdFrC _)
  ip_ev x y := ipFr_evV X.emb 1 lam σ₀ (stdFrC _) (fun τ => by simp [stdFrC, gramC]) x y fun m => hσ _
  tr := MonoidHom.mk' (fun g => (frSub σ₀ (ufGL X.E n g.1)).trans
      (LinearEquiv.smulOfUnit (Units.map σ₀.toMonoidHom (Λ.chr g.2)))) (fun g g' => by
    ext f y
    show σ₀ ((Λ.chr (g * g').2 : X.Kˣ) : X.K) • f (frMul σ₀ (ufGL X.E n (g * g').1)⁻¹ y) =
      σ₀ ((Λ.chr g.2 : X.Kˣ) : X.K) • (σ₀ ((Λ.chr g'.2 : X.Kˣ) : X.K) •
        f (frMul σ₀ (ufGL X.E n g'.1)⁻¹ (frMul σ₀ (ufGL X.E n g.1)⁻¹ y)))
    rw [← frMul_mul, ← _root_.mul_inv_rev, Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, Units.val_mul, map_mul, smul_smul])
  tr_ev g x := by
    funext y
    have h2 := evV_rhoVr_tr X.emb 1 lam σ₀ (ufGL X.E n g.1) x y (frMul σ₀ (ufGL X.E n g.1)⁻¹ y) (fun τ => by
      have := congrArg (fun z : FrS X σ₀ n => z.1 τ) (frMul_mul σ₀ (ufGL X.E n g.1) (ufGL X.E n g.1)⁻¹ y)
      simp only [mul_inv_cancel, frMul_one] at this
      exact this)
    have h3 : evV X.emb 1 lam σ₀ (((Λ.chr g.2 : X.Kˣ) : X.K) • rhoVr X.emb lam (ufGL X.E n g.1) x) =
        σ₀ ((Λ.chr g.2 : X.Kˣ) : X.K) • evV X.emb 1 lam σ₀ (rhoVr X.emb lam (ufGL X.E n g.1) x) :=
      LinearMap.map_smulₛₗ _ _ _
    show σ₀ ((Λ.chr g.2 : X.Kˣ) : X.K) • (evV X.emb 1 lam σ₀ x) (frMul σ₀ (ufGL X.E n g.1)⁻¹ y) =
      (evV X.emb 1 lam σ₀ (((Λ.chr g.2 : X.Kˣ) : X.K) • rhoVr X.emb lam (ufGL X.E n g.1) x)) y
    rw [h3, Pi.smul_apply, h2]
end Fr
section ModP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
abbrev modP (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) (Sp E n)) : Type :=
  ↥M ⧸ (P.asIdeal • (⊤ : Submodule (𝓞 E) ↥M))
def modP.mk (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) (Sp E n)) : ↥M →ₗ[𝓞 E] modP P M :=
  Submodule.mkQ _
def modP.rep {P : HeightOneSpectrum (𝓞 E)} {M : Submodule (𝓞 E) (Sp E n)} (x : modP P M) : Sp E n :=
  ((Quotient.out x : ↥M) : Sp E n)
theorem modP.rep_mem {P : HeightOneSpectrum (𝓞 E)} {M : Submodule (𝓞 E) (Sp E n)} (x : modP P M) : modP.rep x ∈ M := (Quotient.out x : ↥M).2
def modP.lift (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) (Sp E n)) (f : ↥M →ₗ[𝓞 E] 𝓞 E ⧸ P.asIdeal) :
    Module.Dual (𝓞 E ⧸ P.asIdeal) (modP P M) :=
  LinearMap.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := P.asIdeal))
    (Submodule.liftQ _ f (by
      rw [Submodule.smul_le]
      intro r hr x _
      rw [LinearMap.mem_ker, map_smul, quot_smul_def, Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_mul]))
open Classical in

def modP.ext (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) (Sp E n)) (g : modP P M → 𝓞 E ⧸ P.asIdeal) (y : Sp E n) :
    𝓞 E ⧸ P.asIdeal :=
  if h : ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ s • y ∈ M then
    Ring.inverse (Ideal.Quotient.mk P.asIdeal h.choose) * g (modP.mk P M ⟨h.choose • y, h.choose_spec.2⟩)
  else 0
theorem finrank_modP (P : HeightOneSpectrum (𝓞 E)) {M : Submodule (𝓞 E) (Sp E n)} (hM : Submodule.IsLattice E M) :
    Module.finrank (𝓞 E ⧸ P.asIdeal) (modP P M) = n := by
  obtain ⟨co, hco⟩ := exists_coordAt P hM
  let f : ↥M →ₗ[𝓞 E] (Fin n → 𝓞 E ⧸ P.asIdeal) :=
    { toFun := fun x => co x.1
      map_add' := fun x y => hco.add _ (le_locP _ _ x.2) _ (le_locP _ _ y.2)
      map_smul' := fun a x => by
        rw [RingHom.id_apply]
        refine (hco.smul a _ (le_locP _ _ x.2)).trans ?_
        funext i
        simp only [Pi.smul_apply, quot_smul_def, smul_eq_mul] }
  have hsurj : Function.Surjective f := fun c => by
    obtain ⟨x, hx, e⟩ := hco.surj c
    exact ⟨⟨x, hx⟩, e⟩
  have hker : LinearMap.ker f = P.asIdeal • (⊤ : Submodule (𝓞 E) ↥M) := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_smul_top_iff]
    exact ⟨fun h => hco.ker _ x.2 h, fun h => hco.of_smul_mem h⟩
  let e : modP P M ≃ₗ[𝓞 E] (Fin n → 𝓞 E ⧸ P.asIdeal) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)
  have e' : modP P M ≃ₗ[𝓞 E ⧸ P.asIdeal] (Fin n → 𝓞 E ⧸ P.asIdeal) :=
    LinearEquiv.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := P.asIdeal)) e
  rw [e'.finrank_eq, Module.finrank_fin_fun]
def gmapEquiv (M : Submodule (𝓞 E) (Sp E n)) (γ : Sp E n ≃ₗ[E] Sp E n) : ↥M ≃ₗ[𝓞 E] ↥(gmap γ M) :=
  (γ.restrictScalars (𝓞 E)).submoduleMap M
def modP.map (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) (Sp E n)) (γ : Sp E n ≃ₗ[E] Sp E n) :
    modP P M ≃ₗ[𝓞 E ⧸ P.asIdeal] modP P (gmap γ M) :=
  LinearEquiv.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := P.asIdeal))
    (Submodule.Quotient.equiv _ _ (gmapEquiv M γ) (by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]))
end ModP
section LevT
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace DecoSet
abbrev lv (d : DecoSet E n ST SG) (P : ST) : Type := modP P.1 d.1.N
def fv (d : DecoSet E n ST SG) (P : ST) : Module.Dual (𝓞 E ⧸ P.1.asIdeal) (d.lv P) :=
  modP.lift P.1 d.1.N (d.2.fLin P d.1.N (le_locP _ _))
theorem fv_mk (d : DecoSet E n ST SG) (P : ST) (x : ↥d.1.N) : d.fv P (modP.mk P.1 d.1.N x) = d.1.f P x.1 := rfl
theorem fv_ne (d : DecoSet E n ST SG) (P : ST) : d.fv P ≠ 0 := by
  intro h
  obtain ⟨e, he, hf1, -⟩ := d.2.exists_dualBasis
  have h1 : d.fv P (modP.mk P.1 d.1.N ⟨e P, he P⟩) = 1 := (d.fv_mk P _).trans (hf1 P)
  rw [h, LinearMap.zero_apply] at h1
  haveI := P.1.isPrime
  exact zero_ne_one h1
def upL (d : DecoSet E n ST SG) (P : ST) (q : 𝓞 E) (x : d.lv P) : DecoSet E n ST SG := d.up P q (modP.rep x)
abbrev lk (d : DecoSet E n ST SG) (P : ST) : Type := modP P.1 (d.1.kerAt P)
theorem kerAt_lattice (d : DecoSet E n ST SG) (P : ST) : Submodule.IsLattice E (d.1.kerAt P) := by
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ P.1.asIdeal, p ≠ 0 := by
    by_contra H
    push Not at H
    exact P.1.ne_bot ((Submodule.eq_bot_iff _).2 H)
  exact lattice_of_smul d.2.lat d.2.lat (fun x hx => ((d.2.mem_kerAt P x).1 hx).1) hp0
    fun x hx => d.2.smul_mem_kerAt P hp hx
def e1 (d : DecoSet E n ST SG) (P : ST) : Sp E n := d.2.exists_dualBasis.choose P
theorem first_raising_mem_equivariant (d : DecoSet E n ST SG) (P : ST) : d.e1 P ∈ d.1.N := d.2.exists_dualBasis.choose_spec.1 P
theorem functional_firstBasis_eq_one (d : DecoSet E n ST SG) (P : ST) : d.1.f P (d.e1 P) = 1 := d.2.exists_dualBasis.choose_spec.2.1 P
open Classical in

def te (d : DecoSet E n ST SG) (P : ST) (q : 𝓞 E) : d.lk P :=
  if h : q • d.e1 P ∈ d.1.kerAt P then modP.mk P.1 (d.1.kerAt P) ⟨_, h⟩ else 0
theorem te_ne (d : DecoSet E n ST SG) (P : ST) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) :
    d.te P q ≠ 0 := by
  have hm : q • d.e1 P ∈ d.1.kerAt P := d.2.smul_mem_kerAt P hq (d.first_raising_mem_equivariant P)
  unfold te
  rw [dif_pos hm]
  intro h0
  have h1 : q • d.e1 P ∈ P.1.asIdeal • d.1.kerAt P := by
    have := (Submodule.Quotient.mk_eq_zero _).1 h0
    exact (Submodule.mem_smul_top_iff _ _ _).1 this
  obtain ⟨a, ha, r, hr, har⟩ := exists_inv_unif P.1 hq hq2
  have h2 := inv_smul_mem ha h1
  have h3 : a • q • d.e1 P = r • d.e1 P := by
    rw [← algebraMap_smul E q, smul_smul, mul_comm, har, algebraMap_smul]
  rw [h3, d.2.mem_kerAt, d.2.f_smul P r _ (le_locP _ _ (d.first_raising_mem_equivariant P)), d.functional_firstBasis_eq_one, mul_one] at h2
  exact hr (Ideal.Quotient.eq_zero_iff_mem.1 h2.2)
def dnL (d : DecoSet E n ST SG) (P : ST) (g : Module.Dual (𝓞 E ⧸ P.1.asIdeal) (d.lk P)) : DecoSet E n ST SG :=
  d.dn P (modP.ext P.1 (d.1.kerAt P) g)
end DecoSet
end LevT
section MoveLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace DecoSet
end DecoSet
end MoveLemmas
section FormT
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
theorem diagonalTwist_one (P : ST) (d : DecoSet X.E n ST SG) : d.dia1 P 1 = d := by
  classical
  unfold DecoSet.dia1
  rw [← DecoSet.dia_smul_def, Pi.mulSingle_one, one_smul]
theorem diagonalTwist_mul (P : ST) (a b : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (d : DecoSet X.E n ST SG) :
    d.dia1 P (a * b) = (d.dia1 P b).dia1 P a := by
  classical
  unfold DecoSet.dia1
  first
  | rw [← DecoSet.dia_smul_def, ← DecoSet.dia_smul_def, ← DecoSet.dia_smul_def, Pi.mulSingle_mul, mul_smul]
  | simp only [← DecoSet.dia_smul_def, Pi.mulSingle_mul, mul_smul]
theorem diagonalTwist_injective (P : ST) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) {d d' : DecoSet X.E n ST SG} (h : d.dia1 P a = d'.dia1 P a) :
    d = d' := by
  unfold DecoSet.dia1 at h
  rw [← DecoSet.dia_smul_def, ← DecoSet.dia_smul_def] at h
  exact MulAction.injective _ h
theorem functional_diagonalTwist (P : ST) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (d : DecoSet X.E n ST SG) :
    (d.dia1 P a).fv P = (a : 𝓞 X.E ⧸ P.1.asIdeal) • d.fv P := by
  classical
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  show ((Pi.mulSingle P a : DiaG X.E ST) P).1 * d.1.f P x.1 = (a : 𝓞 X.E ⧸ P.1.asIdeal) * d.1.f P x.1
  rw [Pi.mulSingle_eq_same]
theorem rec_lv_smul (g : UF X.E n × GLG X.E n SG) (d : DecoSet X.E n ST SG) (P : ST) :
    ∃ e : d.lv P ≃ₗ[𝓞 X.E ⧸ P.1.asIdeal] (g • d).lv P, d.fv P = ((g • d).fv P).comp e.toLinearMap := by
  refine ⟨modP.map P.1 d.1.N g.1.1, ?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  show d.1.f P x.1 = d.1.f P (g.1.1.symm (g.1.1 x.1))
  rw [LinearEquiv.symm_apply_apply]
theorem rec_lv_of_eq {d₁ d₂ : DecoSet X.E n ST SG} (g : UF X.E n × GLG X.E n SG) (h : g • d₂ = d₁) (P : ST) :
    ∃ e : d₂.lv P ≃ₗ[𝓞 X.E ⧸ P.1.asIdeal] d₁.lv P, d₂.fv P = (d₁.fv P).comp e.toLinearMap := by
  subst h
  exact rec_lv_smul g d₂ P
variable (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
def repD (c : (formGSD C Λ).Cl) : DecoSet X.E n ST SG := (formGSD C Λ).outSec.rep c
def clsD (d : DecoSet X.E n ST SG) : (formGSD C Λ).Cl := (formGSD C Λ).cls d
theorem clsD_repD (c : (formGSD C Λ).Cl) : clsD C Λ (repD C Λ c) = c := (formGSD C Λ).outSec.spec c
theorem class_diagonalTwist_congr (P : ST) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) {d d' : DecoSet X.E n ST SG} (h : clsD C Λ d = clsD C Λ d') :
    clsD C Λ (d.dia1 P a) = clsD C Λ (d'.dia1 P a) := by
  obtain ⟨g, hg⟩ := ((formGSD C Λ).cls_eq_iff _ _).mp h
  refine ((formGSD C Λ).cls_eq_iff _ _).mpr ⟨g, ?_⟩
  rw [← hg]
  exact (DecoSet.dia_smul _ (FormG.incl Λ g) d').symm
def dilD (P : ST) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (c : (formGSD C Λ).Cl) : (formGSD C Λ).Cl :=
  clsD C Λ ((repD C Λ c).dia1 P a)
theorem dilD_one (P : ST) (c : (formGSD C Λ).Cl) : dilD C Λ P 1 c = c := by
  unfold dilD
  rw [diagonalTwist_one, clsD_repD]
theorem dilD_mul (P : ST) (a b : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (c : (formGSD C Λ).Cl) :
    dilD C Λ P (a * b) c = dilD C Λ P a (dilD C Λ P b c) := by
  unfold dilD
  rw [diagonalTwist_mul]
  exact class_diagonalTwist_congr C Λ P a (clsD_repD C Λ _).symm
theorem dilD_fv (P : ST) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (c : (formGSD C Λ).Cl) :
    ∃ e : (repD C Λ (dilD C Λ P a c)).lv P ≃ₗ[𝓞 X.E ⧸ P.1.asIdeal] (repD C Λ c).lv P,
      (repD C Λ (dilD C Λ P a c)).fv P = (a : 𝓞 X.E ⧸ P.1.asIdeal) • ((repD C Λ c).fv P).comp e.toLinearMap := by
  obtain ⟨g, hg⟩ := ((formGSD C Λ).cls_eq_iff (repD C Λ (dilD C Λ P a c)) ((repD C Λ c).dia1 P a)).mp
    (clsD_repD C Λ _)
  have hg' : (FormG.incl Λ g)⁻¹ • repD C Λ (dilD C Λ P a c) = (repD C Λ c).dia1 P a := by
    rw [inv_smul_eq_iff]
    exact hg.symm
  obtain ⟨e, he⟩ := rec_lv_of_eq _ hg' P
  refine ⟨e, ?_⟩
  rw [he, functional_diagonalTwist]
  first
  | rfl
  | (ext x; rfl)
theorem stabilizer_diagonalTwist (P : ST) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (d : DecoSet X.E n ST SG) :
    MulAction.stabilizer (formGSD C Λ).G (d.dia1 P a) = MulAction.stabilizer (formGSD C Λ).G d := by
  ext g
  have hc : g • d.dia1 P a = (g • d).dia1 P a := (DecoSet.dia_smul _ (FormG.incl Λ g) d).symm
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, hc]
  exact ⟨diagonalTwist_injective P a, fun h => by rw [h]⟩
theorem dilD_stab (P : ST) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (c : (formGSD C Λ).Cl) :
    Nat.card (MulAction.stabilizer (formGSD C Λ).G (repD C Λ (dilD C Λ P a c))) =
      Nat.card (MulAction.stabilizer (formGSD C Λ).G (repD C Λ c)) := by
  obtain ⟨g, hg⟩ := ((formGSD C Λ).cls_eq_iff (repD C Λ (dilD C Λ P a c)) ((repD C Λ c).dia1 P a)).mp
    (clsD_repD C Λ _)
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj, stabilizer_diagonalTwist,
    Subgroup.card_map_of_injective (MulAut.conj g).injective]
theorem formGSD_intOf_span (hX : X.Ok) (hC : C.Eqv) (N : DecoSet X.E n ST SG → Submodule (𝓞 X.K) C.V)
    (hs : ∀ (a : UF X.E n × GLG X.E n SG) (d : DecoSet X.E n ST SG),
      N (a • d) = (N d).map ((C.rho a.1).restrictScalars (𝓞 X.K)))
    (hN : ∀ d, Submodule.IsLattice X.K (N d)) :
    Submodule.span X.K ((formGSD C Λ).intOf N : Set (formGSD C Λ).EqFun) = ⊤ := by
  let C' : CoefPk X n (DecoSet X.E n ST SG) := { C with Del := N }
  have h := (formGSD C' Λ).intDel_isLattice (formGSD_ok C' Λ hX ⟨hC.nab_smul, hs, hC.inv⟩) hN
  exact h.span_eq_top
end FormT
theorem rec_N_even (R : Ranks) (j : ℕ) : ∃ a : ℕ, R.N j = 2 * a := by
  obtain ⟨a, ha⟩ := R.k_even
  obtain ⟨b, hb⟩ := R.t_odd
  refine ⟨a + j * (b + 1), ?_⟩
  show R.k + j * (R.t + 1) = _
  rw [ha, hb]
  ring
theorem rec_sInt (R : Ranks) (hc : HCParam R) (i : Fin R.m) :
    (∃ a : ℤ, sExp R (hc.e i) (i.1 + 1) = a) ∧ (∃ a : ℤ, sExp' R (hc.e i) (i.1 + 1) = a) := by
  obtain ⟨z, hz⟩ := hc.e_int i
  obtain ⟨a, ha⟩ := rec_N_even R i.1
  obtain ⟨b, hb⟩ := rec_N_even R (i.1 + 1)
  refine ⟨⟨z - a, ?_⟩, ⟨z - b, ?_⟩⟩
  · unfold sExp; rw [Nat.add_sub_cancel, ha, hz]; push_cast; ring
  · unfold sExp'; rw [hb, hz]; push_cast; ring
section Mem
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
@[reducible] def stepGSD (u : Pr.Word) (j : ℕ) : GSD X.K := formGSD (colVal W u j (Pr.vT u) Pr.vGs) (Λ j)
theorem stepOk (hX : X.Ok) (u : Pr.Word) (j : ℕ) : (stepGSD W Λ u j).Ok :=
  formGSD_ok _ _ hX (colVal_eqv W hX u j _ _)
theorem stepRat (hX : X.Ok) (u : Pr.Word) (j : ℕ) : (stepGSD W Λ u j).Rat :=
  formGSD_rat hX _ _ (roundPk_ratP _ _ hX)
def stepEv (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word) (j : ℕ) :
    (stepGSD W Λ u j).Ev σ₀ :=
  roundEv σ₀ hσ (W.lamTrue u j) (fun d => d.1.Lsh) (Λ j)
abbrev StCl (u : Pr.Word) (j : ℕ) : Type := (stepGSD W Λ u j).Cl
abbrev StStab (u : Pr.Word) (j : ℕ) (c : StCl W Λ u j) : Type :=
  MulAction.stabilizer (stepGSD W Λ u j).G ((stepGSD W Λ u j).outSec.rep c)
open Classical in

def recDGam (hX : X.Ok) : ℕ :=
  Finset.univ.lcm fun u : Pr.Word => (Finset.range (R.m + 1)).lcm fun j =>
    letI := (stepOk W Λ hX u j).fintypeCl
    Finset.univ.lcm fun c : StCl W Λ u j => Nat.card (StStab W Λ u j c)
end Mem
section Glob
variable {X : Fields} {Pr : Primes X} {R : Ranks}
structure DetChr (X : Fields) (m : ℕ) where
  mu : Fin m → Formalism.L2.DIV.Chr X.F X.E X.K
  chi : Formalism.L2.DIV.Chr X.F X.E X.K
namespace DetChr
variable {m : ℕ} (Dc : DetChr X m)
def muAt (i : ℕ) : Formalism.L2.DIV.Chr X.F X.E X.K := if h : i < m then Dc.mu ⟨i, h⟩ else 1
def Unit (σ₀ : X.K →+* ℂ) : Prop := (∀ j x, ‖σ₀ ((Dc.mu j x : X.Kˣ) : X.K)‖ = 1) ∧ ∀ x, ‖σ₀ ((Dc.chi x : X.Kˣ) : X.K)‖ = 1
def TrivF (σ : X.E →ₐ[X.F] X.E) : Prop :=
  (∀ j, (Formalism.L2.DIV.h90 σ).ker ≤ (Dc.mu j).ker) ∧ (Formalism.L2.DIV.h90 σ).ker ≤ Dc.chi.ker
structure Tied (σ₀ : X.K →+* ℂ) (mu : Fin m → Formalism.L2.Host.HChar X.E) (chi : Formalism.L2.Host.HChar X.E) : Prop where
  mu_rat : ∀ j (k : X.Eˣ), σ₀ ((Dc.mu j (Formalism.L2.DIV.ratId X.F X.E k) : X.Kˣ) : X.K) = (((mu j).inf k)⁻¹ : ℂˣ)
  chi_rat : ∀ k : X.Eˣ, σ₀ ((Dc.chi (Formalism.L2.DIV.ratId X.F X.E k) : X.Kˣ) : X.K) = ((chi.inf k)⁻¹ : ℂˣ)
theorem muAt_unit {σ₀ : X.K →+* ℂ} (h : Dc.Unit σ₀) (i : ℕ) (x : (Formalism.L2.DIV.AfE X.F X.E)ˣ) :
    ‖σ₀ ((Dc.muAt i x : X.Kˣ) : X.K)‖ = 1 := by
  unfold muAt
  split_ifs with hi
  · exact h.1 _ x
  · first
    | simp
    | rfl
    | (show ‖σ₀ ((1 : X.Kˣ) : X.K)‖ = 1; simp)
end DetChr
theorem rec_norm_tilde {ξ : Formalism.L2.DIV.Chr X.F X.E X.K} (σ₀ : X.K →+* ℂ) (hξ : ∀ x, ‖σ₀ ((ξ x : X.Kˣ) : X.K)‖ = 1)
    (σ : X.E →ₐ[X.F] X.E) (z : (Formalism.L2.DIV.h90 σ).range) : ‖σ₀ ((Formalism.L2.DIV.tilde σ ξ z : X.Kˣ) : X.K)‖ = 1 := by
  obtain ⟨x, hx⟩ := (Formalism.L2.DIV.h90 σ).rangeRestrict_surjective z
  by_cases h : (Formalism.L2.DIV.h90 σ).ker ≤ ξ.ker
  · have e : Formalism.L2.DIV.tilde σ ξ ((Formalism.L2.DIV.h90 σ).rangeRestrict x) = ξ x := by
      unfold Formalism.L2.DIV.tilde
      rw [dif_pos h]
      exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
    rw [← hx, e]
    exact hξ x
  · have e : Formalism.L2.DIV.tilde σ ξ z = 1 := by
      unfold Formalism.L2.DIV.tilde
      rw [dif_neg h]
      rfl
    rw [e]
    simp
theorem rec_norm_detTw {ξ : Formalism.L2.DIV.Chr X.F X.E X.K} (σ₀ : X.K →+* ℂ) (hξ : ∀ x, ‖σ₀ ((ξ x : X.Kˣ) : X.K)‖ = 1)
    (σ : X.E →ₐ[X.F] X.E) {n : ℕ} (g : GL (Fin n) (Formalism.L2.DIV.AfE X.F X.E)) :
    ‖σ₀ ((Formalism.L2.DIV.detTw σ ξ g : X.Kˣ) : X.K)‖ = 1 := by
  unfold Formalism.L2.DIV.detTw
  split_ifs with h
  · exact rec_norm_tilde σ₀ hξ σ _
  · simp
variable (W : Wts X Pr.Word R) in

structure ChainGlob (σ₀ : X.K →+* ℂ) where
  hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)
  chr : DetChr X R.m
  chr_unit : chr.Unit σ₀

  sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)

  S : Set ℕ

  ι : Type
  [ιFin : Fintype ι]

  mu : ι → Formalism.L2.DIV.Tup X.F X.E X.K S

  L : ∀ a, ChIdx X Pr R (QE sel (mu a : Formalism.L2.DIV.Chr X.F X.E X.K))
  twOk : ∀ a u j, (chF W sel (mu a) (L a) u j).Ok
attribute [instance] ChainGlob.ιFin
abbrev FamStab (F : GFam X.K) (c : F.Cl) : Type := MulAction.stabilizer (F.G c.1) ((F.mem c.1).outSec.rep c.2)
open Classical in

def famLcm (F : GFam X.K) (h : F.Ok) : ℕ :=
  letI := h.fintypeCl
  Finset.univ.lcm fun c : F.Cl => Nat.card (FamStab F c)
variable {W : Wts X Pr.Word R} {σ₀ : X.K →+* ℂ}
open Classical in

def twDGam (G : ChainGlob W σ₀) : ℕ :=
  Finset.univ.lcm fun a : G.ι => Finset.univ.lcm fun u : Pr.Word => (Finset.range (R.m + 1)).lcm fun j =>
    famLcm (chF W G.sel (G.mu a) (G.L a) u j) (G.twOk a u j)
end Glob
section Mem2
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
set_option linter.unusedVariables false in

@[irreducible] def recDGamAll (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) {σ₀ : X.K →+* ℂ} (hX : X.Ok) (G : ChainGlob W σ₀) : ℕ := dGamAut X R
variable {W Λ}
theorem recDGamAll_eq {σ₀ : X.K →+* ℂ} (hX : X.Ok) (G : ChainGlob W σ₀) : recDGamAll W Λ hX G = dGamAut X R := by
  first
  | (unfold recDGamAll; rfl)
  | (delta recDGamAll; rfl)
  | rfl
theorem recDGamAll_pos {σ₀ : X.K →+* ℂ} (hX : X.Ok) (G : ChainGlob W σ₀) : 0 < recDGamAll W Λ hX G := by
  rw [recDGamAll_eq hX G]
  exact dGamAut_pos hX
theorem recDGamAll_dvd {σ₀ : X.K →+* ℂ} (hX : X.Ok) (G : ChainGlob W σ₀) (u : Pr.Word) (j : ℕ) (hj : j ≤ R.m)
    (c : StCl W Λ u j) : Nat.card (StStab W Λ u j c) ∣ recDGamAll W Λ hX G := by
  rw [recDGamAll_eq hX G]
  exact formGSD_stab_dvd_dGamAut hX (by first
      | (show R.k + j * (R.t + 1) ≤ R.k + R.m * (R.t + 1); exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
      | (unfold Ranks.N; nlinarith)) _ _ _
variable (W Λ) in

def repPt (hc : Formalism.BasicNotions.CMData X.F X.E) (u : Pr.Word) (j : ℕ) (c : StCl W Λ u j) : GL (Fin (R.N j)) (Formalism.L2.DIV.AfE X.F X.E) :=
  letI : NeZero (R.N j) := ⟨(R.N_pos j).ne'⟩
  ((ptOf hc (R.N j) (Pr.vT u) Pr.vGs ((stepGSD W Λ u j).outSec.rep c) : GL (Fin (R.N j)) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)))
variable (W Λ) in
open Classical in

def rhoK (Dc : DetChr X R.m) (u : Pr.Word) (i : ℕ) (c : StCl W Λ u i) : X.Kˣ :=
  if hc : Formalism.BasicNotions.CMData X.F X.E then
    (Formalism.L2.DIV.detTw hc.sig (Dc.muAt i) (repPt W Λ hc u i c))⁻¹ *
      (Formalism.L2.DIV.detTw hc.sig Dc.chi (repPt W Λ hc u i c)) ^ (-((R.N (i + 1) / 2 : ℕ) : ℤ))
  else 1
variable (W Λ) in
open Classical in

def rhoK' (Dc : DetChr X R.m) (u : Pr.Word) (i : ℕ) (c : StCl W Λ u (i + 1)) : X.Kˣ :=
  if hc : Formalism.BasicNotions.CMData X.F X.E then
    Formalism.L2.DIV.detTw hc.sig (Dc.muAt i) (repPt W Λ hc u (i + 1) c) *
      (Formalism.L2.DIV.detTw hc.sig Dc.chi (repPt W Λ hc u (i + 1) c)) ^ (((R.N i / 2 : ℕ) : ℤ))
  else 1
theorem rec_norm_units (σ₀ : X.K →+* ℂ) {a b : X.Kˣ} (ha : ‖σ₀ (a : X.K)‖ = 1) (hb : ‖σ₀ (b : X.K)‖ = 1) (z : ℤ) :
    ‖σ₀ ((a⁻¹ * b ^ z : X.Kˣ) : X.K)‖ = 1 ∧ ‖σ₀ ((a * b ^ z : X.Kˣ) : X.K)‖ = 1 := by
  have key : ∀ (c : X.Kˣ), ‖σ₀ (c : X.K)‖ = 1 → ∀ z : ℤ, ‖σ₀ ((c ^ z : X.Kˣ) : X.K)‖ = 1 := by
    intro c hc z
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, norm_zpow, hc, _root_.one_zpow]
  have hai : ‖σ₀ ((a⁻¹ : X.Kˣ) : X.K)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv, ha, inv_one]
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul, hai, key b hb z, one_mul]
  · rw [Units.val_mul, map_mul, norm_mul, ha, key b hb z, one_mul]
theorem rhoK_norm {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) (u : Pr.Word) (i : ℕ) (c : StCl W Λ u i) :
    ‖σ₀ (rhoK W Λ G.chr u i c : X.K)‖ = 1 := by
  unfold rhoK
  split_ifs with hc
  · exact (rec_norm_units σ₀ (rec_norm_detTw σ₀ (fun x => G.chr.muAt_unit G.chr_unit i x) hc.sig _)
      (rec_norm_detTw σ₀ G.chr_unit.2 hc.sig _) _).1
  · simp
theorem rhoK'_norm {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) (u : Pr.Word) (i : ℕ) (c : StCl W Λ u (i + 1)) :
    ‖σ₀ (rhoK' W Λ G.chr u i c : X.K)‖ = 1 := by
  unfold rhoK'
  split_ifs with hc
  · exact (rec_norm_units σ₀ (rec_norm_detTw σ₀ (fun x => G.chr.muAt_unit G.chr_unit i x) hc.sig _)
      (rec_norm_detTw σ₀ G.chr_unit.2 hc.sig _) _).2
  · simp
variable (W) in

def sSharpC (u : Pr.Word) (i : ℕ) (τ : X.Tau) : ℤ := ⌊sExp' R ((RowPar.of (W.hc u τ)).eAt i) (i + 1)⌋
variable (W) in

def sDivC (u : Pr.Word) (i : ℕ) (τ : X.Tau) : ℤ := ⌊sExp R ((RowPar.of (W.hc u τ)).eAt i) (i + 1)⌋
def dePow (σ₀ : X.K →+* ℂ) (n : ℕ) (e : X.Tau → ℤ) (y : FrS X σ₀ n) : ℂ := ∏ τ, deFr y τ ^ e τ
theorem dePow_ne (σ₀ : X.K →+* ℂ) (n : ℕ) (e : X.Tau → ℤ) (y : FrS X σ₀ n) : dePow σ₀ n e y ≠ 0 := by
  unfold dePow
  exact Finset.prod_ne_zero_iff.mpr fun τ _ => zpow_ne_zero _ (y.2 τ).ne_zero
variable (W Λ) in

structure ChainArg {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) (u : Pr.Word) where
  kk : ∀ i, ClsKer (stepGSD W Λ u i) (stepGSD W Λ u (i + 1))
  unf : ∀ i, StCl W Λ u i → StCl W Λ u (i + 1) → ((FrS X σ₀ (R.N i) → ℂ) →ₗ[ℂ] (FrS X σ₀ (R.N (i + 1)) → ℂ))
  unf_ev : ∀ i (L : StCl W Λ u i) (L' : StCl W Λ u (i + 1)) (x : (stepGSD W Λ u i).V),
    mulFun (fun y' => (dePow σ₀ (R.N (i + 1)) (sDivC W u i) y')⁻¹)
        (unf i L L' (mulFun (dePow σ₀ (R.N i) (sSharpC W u i)) ((stepEv W Λ σ₀ G.hσ u i).ev x))) =
      (σ₀ (rhoK W Λ G.chr u i L : X.K) * σ₀ (rhoK' W Λ G.chr u i L' : X.K))⁻¹ •
        (stepEv W Λ σ₀ G.hσ u (i + 1)).ev
          ((kk i).k ((stepGSD W Λ u i).outSec.rep L) ((stepGSD W Λ u (i + 1)).outSec.rep L') x)
def recUnf {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) (u : Pr.Word) (kk : ∀ i, ClsKer (stepGSD W Λ u i) (stepGSD W Λ u (i + 1))) (i : ℕ)
    (L : StCl W Λ u i) (L' : StCl W Λ u (i + 1)) : (FrS X σ₀ (R.N i) → ℂ) →ₗ[ℂ] (FrS X σ₀ (R.N (i + 1)) → ℂ) :=
  (σ₀ (rhoK W Λ G.chr u i L : X.K) * σ₀ (rhoK' W Λ G.chr u i L' : X.K))⁻¹ •
    ((mulFun (dePow σ₀ (R.N (i + 1)) (sDivC W u i))).comp
      (((stepEv W Λ σ₀ G.hσ u i).extend ((stepEv W Λ σ₀ G.hσ u (i + 1)).ev.comp
        ((kk i).k ((stepGSD W Λ u i).outSec.rep L) ((stepGSD W Λ u (i + 1)).outSec.rep L')))).comp
          (mulFun fun y => (dePow σ₀ (R.N i) (sSharpC W u i) y)⁻¹)))
theorem recUnf_sharp {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) (u : Pr.Word) (kk : ∀ i, ClsKer (stepGSD W Λ u i) (stepGSD W Λ u (i + 1))) (i : ℕ)
    (L : StCl W Λ u i) (L' : StCl W Λ u (i + 1)) (f : FrS X σ₀ (R.N i) → ℂ) :
    mulFun (fun y' => (dePow σ₀ (R.N (i + 1)) (sDivC W u i) y')⁻¹)
        (recUnf G u kk i L L' (mulFun (dePow σ₀ (R.N i) (sSharpC W u i)) f)) =
      (σ₀ (rhoK W Λ G.chr u i L : X.K) * σ₀ (rhoK' W Λ G.chr u i L' : X.K))⁻¹ •
        (stepEv W Λ σ₀ G.hσ u i).extend ((stepEv W Λ σ₀ G.hσ u (i + 1)).ev.comp
          ((kk i).k ((stepGSD W Λ u i).outSec.rep L) ((stepGSD W Λ u (i + 1)).outSec.rep L'))) f := by
  have h1 : mulFun (fun y => (dePow σ₀ (R.N i) (sSharpC W u i) y)⁻¹) (mulFun (dePow σ₀ (R.N i) (sSharpC W u i)) f) = f := by
    funext y
    simp only [mulFun, LinearMap.coe_mk, AddHom.coe_mk]
    first
    | rw [inv_mul_cancel_left₀ (dePow_ne _ _ _ y)]
    | field_simp
  have e0 : recUnf G u kk i L L' (mulFun (dePow σ₀ (R.N i) (sSharpC W u i)) f) =
      (σ₀ (rhoK W Λ G.chr u i L : X.K) * σ₀ (rhoK' W Λ G.chr u i L' : X.K))⁻¹ • mulFun (dePow σ₀ (R.N (i + 1)) (sDivC W u i)) ((stepEv W Λ σ₀ G.hσ u i).extend ((stepEv W Λ σ₀ G.hσ u (i + 1)).ev.comp
          ((kk i).k ((stepGSD W Λ u i).outSec.rep L) ((stepGSD W Λ u (i + 1)).outSec.rep L'))) (mulFun (fun y => (dePow σ₀ (R.N i) (sSharpC W u i) y)⁻¹) (mulFun (dePow σ₀ (R.N i) (sSharpC W u i)) f))) := rfl
  rw [h1] at e0
  funext y'
  have hd := dePow_ne σ₀ (R.N (i + 1)) (sDivC W u i) y'
  have e1 : (recUnf G u kk i L L' (mulFun (dePow σ₀ (R.N i) (sSharpC W u i)) f)) y' = (σ₀ (rhoK W Λ G.chr u i L : X.K) * σ₀ (rhoK' W Λ G.chr u i L' : X.K))⁻¹ * ((dePow σ₀ (R.N (i + 1)) (sDivC W u i)) y' * (stepEv W Λ σ₀ G.hσ u i).extend ((stepEv W Λ σ₀ G.hσ u (i + 1)).ev.comp
          ((kk i).k ((stepGSD W Λ u i).outSec.rep L) ((stepGSD W Λ u (i + 1)).outSec.rep L'))) f y') := by
    rw [e0]
    rfl
  show ((dePow σ₀ (R.N (i + 1)) (sDivC W u i)) y')⁻¹ * (recUnf G u kk i L L' (mulFun (dePow σ₀ (R.N i) (sSharpC W u i)) f)) y' = (σ₀ (rhoK W Λ G.chr u i L : X.K) * σ₀ (rhoK' W Λ G.chr u i L' : X.K))⁻¹ * (stepEv W Λ σ₀ G.hσ u i).extend ((stepEv W Λ σ₀ G.hσ u (i + 1)).ev.comp
          ((kk i).k ((stepGSD W Λ u i).outSec.rep L) ((stepGSD W Λ u (i + 1)).outSec.rep L'))) f y'
  rw [e1, mul_left_comm, inv_mul_cancel_left₀ hd]
def ChainArg.ofKer {σ₀ : X.K →+* ℂ} {G : ChainGlob W σ₀} {u : Pr.Word} (kk : ∀ i, ClsKer (stepGSD W Λ u i) (stepGSD W Λ u (i + 1))) :
    ChainArg W Λ G u where
  kk := kk
  unf := recUnf G u kk
  unf_ev i L L' x :=
    (recUnf_sharp G u kk i L L' ((stepEv W Λ σ₀ G.hσ u i).ev x)).trans
      (congrArg (fun f : FrS X σ₀ (R.N (i + 1)) → ℂ =>
          (σ₀ (rhoK W Λ G.chr u i L : X.K) * σ₀ (rhoK' W Λ G.chr u i L' : X.K))⁻¹ • f)
        ((stepEv W Λ σ₀ G.hσ u i).extend_ev ((stepEv W Λ σ₀ G.hσ u (i + 1)).ev.comp
          ((kk i).k ((stepGSD W Λ u i).outSec.rep L) ((stepGSD W Λ u (i + 1)).outSec.rep L'))) x))
def recChain (hX : X.Ok) (σ₀ : X.K →+* ℂ) (G : ChainGlob W σ₀) (u : Pr.Word) (A : ChainArg W Λ G u) :
    ColumnChain R X.Tau (W.hc u) where
  cls := StCl W Λ u
  clsFin := fun i => (stepOk W Λ hX u i).fintypeCl
  stab := StStab W Λ u
  stabGrp := fun _ _ => inferInstance
  stabFin := fun i c => (stepOk W Λ hX u i).fin_stab _
  DGam := recDGamAll W Λ hX G
  DGam_pos := recDGamAll_pos hX G
  dvd_DGam := fun j hj c => recDGamAll_dvd hX G u j hj c
  Y := fun i => FrS X σ₀ (R.N i)
  de := fun _ y τ => deFr y τ
  de_ne := fun _ y τ => (y.2 τ).ne_zero
  rhoDet := fun i c => σ₀ (rhoK W Λ G.chr u i c : X.K)
  rhoDet' := fun i c => σ₀ (rhoK' W Λ G.chr u i c : X.K)
  rho_norm := fun i _ c => rhoK_norm G u i c
  rho'_norm := fun i _ c => rhoK'_norm G u i c
  unf := A.unf
  sSharp := sSharpC W u
  sSharp_eq := fun i h τ => by
    obtain ⟨a, ha⟩ := (rec_sInt R (W.hc u τ) ⟨i, h⟩).2
    have e : (RowPar.of (W.hc u τ)).eAt i = (W.hc u τ).e ⟨i, h⟩ := by
      unfold RowPar.eAt
      rw [dif_pos h]
      rfl
    unfold sSharpC
    rw [e]
    simp only at ha
    rw [ha, Int.floor_intCast]
  sDiv := sDivC W u
  sDiv_eq := fun i h τ => by
    obtain ⟨a, ha⟩ := (rec_sInt R (W.hc u τ) ⟨i, h⟩).1
    have e : (RowPar.of (W.hc u τ)).eAt i = (W.hc u τ).e ⟨i, h⟩ := by
      unfold RowPar.eAt
      rw [dif_pos h]
      rfl
    unfold sDivC
    rw [e]
    simp only at ha
    rw [ha, Int.floor_intCast]
structure AtTNum where
  Dstar : ℝ
  Dstar_pos : 0 < Dstar
  GamP : ℝ
  one_lt_gammaP : 1 < GamP
variable (W Λ) in

def duStarC (u : Pr.Word) : ℕ :=
  Nat.card (formGSD (colVal W u 0 ∅ Pr.vGs) (Λ 0)).Cl * Module.finrank X.K (colVal W u 0 (∅ : Finset _) Pr.vGs).V
theorem duStarC_pos (hX : X.Ok) (u : Pr.Word) : 0 < duStarC W Λ u := by
  have : NeZero (R.N 0) := ⟨(R.N_pos 0).ne'⟩
  have h1 : Finite (formGSD (colVal W u 0 ∅ Pr.vGs) (Λ 0)).Cl := (formGSD_ok _ _ hX (colVal_eqv W hX u 0 _ _)).fin_orb
  have h2 : Nonempty (formGSD (colVal W u 0 ∅ Pr.vGs) (Λ 0)).Cl :=
    ⟨(formGSD (colVal W u 0 ∅ Pr.vGs) (Λ 0)).cls (DecoSet.base X.E (R.N 0) ∅ Pr.vGs)⟩
  exact Nat.mul_pos Nat.card_pos (CoefPk.finrank_pos _)
theorem stepFi_fd (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word) (j : ℕ) :
    FiniteDimensional ℂ (stepEv W Λ σ₀ hσ u j).Fi := by
  rw [← (stepEv W Λ σ₀ hσ u j).span_basis ((stepGSD W Λ u j).hB (stepOk W Λ hX u j))]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
theorem step_opOn_dia (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word) (j : ℕ)
    (P : {P // P ∈ Pr.vT u}) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (φ : (stepGSD W Λ u j).EqFun) :
    (stepEv W Λ σ₀ hσ u j).opOn (DecoSet.dia1 P a) ((stepEv W Λ σ₀ hσ u j).emb φ) =
      (stepEv W Λ σ₀ hσ u j).emb (diamondOperatorOnForms' (colVal W u j (Pr.vT u) Pr.vGs) (Λ j) P a φ) := by
  funext c
  rw [(stepEv W Λ σ₀ hσ u j).opOn_emb, (stepEv W Λ σ₀ hσ u j).emb_apply, diamond_action_apply]
def rhoTC (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word)
    (hfree : (stepGSD W Λ u 0).Free) (P : {P // P ∈ Pr.vT u}) :
    (𝓞 X.E ⧸ P.1.asIdeal)ˣ →* ((StCl W Λ u 0 → FrS X σ₀ (R.N 0) → ℂ) →ₗ[ℂ] (StCl W Λ u 0 → FrS X σ₀ (R.N 0) → ℂ)) where
  toFun a := (stepEv W Λ σ₀ hσ u 0).opOn (DecoSet.dia1 P a)
  map_one' := by
    have : (DecoSet.dia1 P 1 : DecoSet X.E (R.N 0) (Pr.vT u) Pr.vGs → _) = fun d => d := funext fun d => diagonalTwist_one P d
    rw [this]
    exact (stepEv W Λ σ₀ hσ u 0).opOn_id hfree
  map_mul' a b := by
    have h := (stepEv W Λ σ₀ hσ u 0).opOn_comp hfree (DecoSet.dia1 P a) (DecoSet.dia1 P b) (fun _ _ => rfl)
    have e : (fun d : DecoSet X.E (R.N 0) (Pr.vT u) Pr.vGs => (d.dia1 P a).dia1 P b) = DecoSet.dia1 P (a * b) :=
      funext fun d => by rw [mul_comm, diagonalTwist_mul]
    rw [← e]
    exact h.symm
def recAtT (hX : X.Ok) (hPr : Pr.Ok) (hf : X.f = R.f) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
    (u : Pr.Word) (G : ChainGlob W σ₀) (A : ChainArg W Λ G u) (Ps : CharT X Pr) (hPs : Ps.Ok) (hfree : (stepGSD W Λ u 0).Free) (N : AtTNum) :
    ColumnsAtT R (recChain hX σ₀ G u A) where
  T := Pr.T u
  T_prime := hPr.T_prime u
  vT := {P // P ∈ Pr.vT u}
  vTFin := inferInstance
  card_vT := by rw [Fintype.card_coe, hPr.vT_card u, hf]
  Fv := fun P => 𝓞 X.E ⧸ P.1.asIdeal
  FvField := fun P => resField P.1
  FvFin := fun P => resFintype P.1
  FvDec := fun _ => Classical.decEq _
  card_Fv := fun P => by
    rw [← @Nat.card_eq_fintype_card _ (resFintype P.1)]
    exact card_quotient_eq_prime hPr u P
  psiT := fun P => Ps.psiC σ₀ u P
  psiT_ne := fun P => hPs.psiC_ne σ₀ u P
  rhoT := fun P => rhoTC σ₀ hσ u hfree P
  Mu0 := (stepEv W Λ σ₀ hσ u 0).Fi
  Mu0_fd := stepFi_fd hX σ₀ hσ u 0
  Mu0_stable := fun P a => by
    show Submodule.map ((stepEv W Λ σ₀ hσ u 0).opOn (DecoSet.dia1 P a)) (stepEv W Λ σ₀ hσ u 0).Fi ≤ _
    unfold GSD.Ev.Fi
    rw [Submodule.map_span_le]
    rintro _ ⟨φ, rfl⟩
    rw [step_opOn_dia]
    exact Submodule.subset_span ⟨_, rfl⟩
  duStar := duStarC W Λ u
  duStar_pos := duStarC_pos hX u
  Dstar := N.Dstar
  Dstar_pos := N.Dstar_pos
  GamP := N.GamP
  one_lt_gammaP := N.one_lt_gammaP
section Levs
variable {X : Fields} {Pr : Primes X} {R : Ranks}
abbrev recLevS (Ch : Chars X Pr R.m) : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs := colLevS Ch
def recursiveLevelFamily (Ch : Chars X Pr R.m) (j : ℕ) : LevFam X.E X.K (R.N j) Pr.vGs := if R.m ≤ j then colLev Ch j else colLevS Ch j
end Levs
@[reducible] def stepH (hX : X.Ok) (u : Pr.Word) (j : ℕ) : HLat X.K :=
  (stepGSD W Λ u j).toH (stepOk W Λ hX u j) (stepGSD W Λ u j).intDel
theorem rec_delAtr_lattice {n : ℕ} (lam : X.Tau → DomWeight n) {M : Submodule (𝓞 X.E) (Sp X.E n)}
    (hM : Submodule.IsLattice X.E M) : Submodule.IsLattice X.K (delAtr X.emb lam M) :=
  (nablaDeltaLattice_holds X.K X.Tau n lam _ fun τ =>
    (dualFrameLattice_holds X.K n 1 _ (by simp) (tauLatticeLattice_holds X.E X.K X.Tau n X.emb τ _ hM)).1).2
theorem stepH_good (hX : X.Ok) (u : Pr.Word) (j : ℕ) : (stepH (W := W) (Λ := Λ) hX u j).Good :=
  ((stepRat W Λ hX u j).posH (stepOk W Λ hX u j)).good
    ((stepGSD W Λ u j).intDel_isLattice (stepOk W Λ hX u j) fun d =>
      rec_delAtr_lattice (W.lamTrue u j) (d : DecoSet X.E (R.N j) (Pr.vT u) Pr.vGs).2.Lsh_lattice)
theorem rec_LshKer_lattice {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E n ST SG) (P : ST) :
    Submodule.IsLattice X.E (d.1.LshKer P) := by
  refine lattice_between d.2.L_lattice d.2.Lsh_lattice (fun x hx => ?_) ?_
  · exact Submodule.subset_span ⟨d.2.L_le_Lsh hx, ((d.2.mem_L x).1 hx).2 P⟩
  · unfold Deco.LshKer
    rw [Submodule.span_le]
    exact fun x hx => hx.1
variable (W Λ) in

def stepBv (u : Pr.Word) (j : ℕ) (P : {P // P ∈ Pr.vT u}) : Submodule (𝓞 X.K) (stepGSD W Λ u j).EqFun :=
  (stepGSD W Λ u j).intOf fun d => BvLat W u j P d
theorem stepBv_span (hX : X.Ok) (u : Pr.Word) (j : ℕ) (P : {P // P ∈ Pr.vT u}) :
    Submodule.span X.K (stepBv W Λ u j P : Set (stepGSD W Λ u j).EqFun) = ⊤ := by
  exact formGSD_intOf_span _ _ hX (colVal_eqv W hX u j _ _) _ (BvLat_smul W u j P)
    fun d => rec_delAtr_lattice (W.lamTrue u j) (rec_LshKer_lattice d P)
theorem step_dia_mem (u : Pr.Word) (j : ℕ) (P : {P // P ∈ Pr.vT u}) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ)
    {x : (stepGSD W Λ u j).EqFun} (hx : x ∈ (stepGSD W Λ u j).intDel) :
    diamondOperatorOnForms' (colVal W u j (Pr.vT u) Pr.vGs) (Λ j) P a x ∈ (stepGSD W Λ u j).intDel := by
  intro d
  rw [diamond_action_apply]
  have h1 := hx (DecoSet.dia1 P a d)
  have h2 : (stepGSD W Λ u j).Del (DecoSet.dia1 P a d) = (stepGSD W Λ u j).Del d := by
    show delAtr X.emb (W.lamTrue u j) (d.1.dia _).Lsh = delAtr X.emb (W.lamTrue u j) d.1.Lsh
    rw [Deco.Lsh_dia]
  rw [← h2]
  exact h1
structure XpArg {hc : X.Tau → HCParam R} (σ₀ : X.K →+* ℂ) (C : ColumnChain R X.Tau hc) (P : PeriodMap R C) where
  clsP : Type
  [clsPFin : Fintype clsP]
  stabilizer₂ : clsP → Type
  [stabPGrp : ∀ c, Group (stabilizer₂ c)]
  [stabPFin : ∀ c, Finite (stabilizer₂ c)]
  til : clsP → C.cls R.m
  stabMap : ∀ c, stabilizer₂ c →* C.stab R.m (til c)
  stabMap_inj : ∀ c, Function.Injective (stabMap c)
  evz_til : ∀ φ ψ : C.cls R.m → C.Y R.m → ℂ, (∀ c, φ (til c) = ψ (til c)) → P.evz φ = P.evz ψ
  ptC : Submodule ℂ P.Wrow
  ipP : P.Wrow →ₗ⋆[ℂ] P.Wrow →ₗ[ℂ] ℂ
  ptLat : HLat X.K
  ptLat_good : ptLat.Good
  ptEmb : ptLat.V →ₛₗ[σ₀] P.Wrow
  ptEmb_basis : LinearIndependent ℂ (fun a => ptEmb (ptLat.b a)) ∧
    Submodule.span ℂ (Set.range (fun a => ptEmb (ptLat.b a))) = ptC
  ptEmb_norm : ∀ x, (Formalism.HermitianLatticesTheory.majAt ptLat.b ptLat.X (InfinitePlace.mk σ₀) x x).re = (ipP (ptEmb x) (ptEmb x)).re
  beOn : X.Tau → ℝ
  beOn_nonneg : ∀ τ, 0 ≤ beOn τ
  thN : ∀ i, (X.K →+* ℂ) → C.cls i → C.cls (i + 1) → ℝ
  thN_nonneg : ∀ i s L L', 0 ≤ thN i s L L'
  thFree : ∀ i, (X.K →+* ℂ) → C.cls i → C.cls (i + 1) → ℝ
  thFree_nonneg : ∀ i s L L', 0 ≤ thFree i s L L'
open Classical in

def tauOfR (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) : {P // P ∈ Pr.vT u} ≃ X.Tau :=
  haveI := hX.nonempty_Tau
  if hw : (Pr.T u : 𝓞 X.K) ∈ w.asIdeal then Equiv.ofBijective _ (tauOfC_bijective hX hPr u w hw)
  else Fintype.equivOfCardEq (by rw [Fintype.card_coe, hPr.vT_card u]; rfl)
def recForms (hX : X.Ok) (hPr : Pr.Ok) (hf : X.f = R.f) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
    (u : Pr.Word) (G : ChainGlob W σ₀) (A : ChainArg W Λ G u) (Ps : CharT X Pr) (hPs : Ps.Ok) (hfree : (stepGSD W Λ u 0).Free) (N : AtTNum)
    (Pl : Rows.Places X.K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 X.K)) (P : PeriodMap R (recChain hX σ₀ G u A))
    (Xp : XpArg σ₀ (recChain hX σ₀ G u A) P) :
    MemberForms X.K σ₀ Pl X.Tau (W.hc u) (recChain hX σ₀ G u A) (recAtT hX hPr hf σ₀ hσ u G A Ps hPs hfree N) P where
  lv := fun i v c => (repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).lv v
  lvAcg := fun _ _ _ => inferInstance
  lvMod := fun i v c => (inferInstance : Module (𝓞 X.E ⧸ v.1.asIdeal) ((repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).lv v))
  lv_rank := fun i v c => finrank_modP v.1 (repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).2.lat
  fv := fun i v c => (repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).fv v
  fv_ne := fun i v c => (repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).fv_ne v
  up := fun i v c x => clsD _ (Λ i) ((repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).upL v (Pr.T u : 𝓞 X.E) x)
  upT := fun i v c x => (stepEv W Λ σ₀ hσ u i).trPt ((repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).upL v (Pr.T u : 𝓞 X.E) x)
  lk := fun i v c => (repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).lk v
  lkAcg := fun _ _ _ => inferInstance
  lkMod := fun i v c => (inferInstance : Module (𝓞 X.E ⧸ v.1.asIdeal) ((repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).lk v))
  lk_rank := fun i v c => finrank_modP v.1 ((repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).kerAt_lattice v)
  te := fun i v c => (repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).te v (Pr.T u : 𝓞 X.E)
  te_ne := fun i v c => (repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).te_ne v (T_unif hX hPr u v).1 (T_unif hX hPr u v).2
  dn := fun i v c g => clsD _ (Λ i) ((repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).dnL v g)
  dnT := fun i v c g => (stepEv W Λ σ₀ hσ u i).trPt ((repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).dnL v g)
  dil := fun i v a c => dilD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) v a c
  dilT := fun i v a c => (stepEv W Λ σ₀ hσ u i).trPt ((repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).dia1 v a)
  dil_one := fun i v c => dilD_one _ _ v c
  dil_mul := fun i v a b c => dilD_mul _ _ v a b c
  dil_fv := fun i v a c => dilD_fv _ _ v a c
  dil_stab := fun i v a c => dilD_stab _ _ v a c
  rhoT_dil := fun _ _ _ _ => rfl
  tauOf := fun w => tauOfR hX hPr u (pw w)
  seenP := fun w => open Classical in decide (seenC Pr u (pw w))
  lam := fun j τ => W.lamN u j τ
  lam_eq := fun j hj τ i => Examples₂.lamOf_eq (W.hc u τ) j hj i
  sg := W.sgW
  Fi := fun i => (stepEv W Λ σ₀ hσ u i).Fi
  Fi_zero := rfl
  ipV := fun i _ => (stepEv W Λ σ₀ hσ u i).ip
  lat := fun i => stepH (W := W) (Λ := Λ) hX u i
  lat_good := fun i => stepH_good hX u i
  emb := fun i => (stepEv W Λ σ₀ hσ u i).emb
  emb_basis := fun i => ⟨(stepEv W Λ σ₀ hσ u i).emb_li (stepOk W Λ hX u i) _
    ((stepGSD W Λ u i).hB (stepOk W Λ hX u i)).linearIndependent, (stepEv W Λ σ₀ hσ u i).span_basis _⟩
  emb_norm := fun i x => (stepEv W Λ σ₀ hσ u i).norm_eq (stepOk W Λ hX u i) (stepRat W Λ hX u i) hσ x
  rhoT_lat := fun v a x hx => ⟨diamondOperatorOnForms' (colVal W u 0 (Pr.vT u) Pr.vGs) (Λ 0) v a x, step_dia_mem u 0 v a hx,
    (step_opOn_dia σ₀ hσ u 0 v a x).symm⟩
  Bw := fun i w v => Submodule.span (intW Pl w) (stepBv W Λ u i v : Set (stepGSD W Λ u i).EqFun)
  Bw_span := fun i w v => by
    rw [eq_top_iff, ← stepBv_span hX u i v]
    exact Submodule.span_mono Submodule.subset_span
  clsP := Xp.clsP
  clsPFin := Xp.clsPFin
  stabilizer₂ := Xp.stabilizer₂
  stabPGrp := Xp.stabPGrp
  stabPFin := Xp.stabPFin
  til := Xp.til
  stabMap := Xp.stabMap
  stabMap_inj := Xp.stabMap_inj
  evz_til := Xp.evz_til
  ptC := Xp.ptC
  ipP := Xp.ipP
  ptLat := Xp.ptLat
  ptLat_good := Xp.ptLat_good
  ptEmb := Xp.ptEmb
  ptEmb_basis := Xp.ptEmb_basis
  ptEmb_norm := Xp.ptEmb_norm
  beOn := Xp.beOn
  beOn_nonneg := Xp.beOn_nonneg
  thFree := Xp.thFree
  thFree_nonneg := Xp.thFree_nonneg
end Mem2
section Xp
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  {SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (hSG : Pr.vGs ⊆ SG')
  (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
@[reducible] def rowGSD : GSD X.K := formGSD (rowVal W SG') ΛM
@[reducible] def ptGSD : GSD X.K :=
  formGSD (roundPk X W.sgTrue fun d : DecoSet X.E (R.N R.m - 1) ∅ SG' => d.1.N) ΛM.inv
theorem ptOk (hX : X.Ok) : (ptGSD W ΛM).Ok :=
  formGSD_ok _ _ hX
    { nab_smul := fun _ _ => roundPk_nab X _ _ rfl
      del_smul := fun _ _ => roundPk_del X _ _ rfl
      inv := roundPk_inv X _ _ hX.emb_star }
theorem ptRat (hX : X.Ok) : (ptGSD W ΛM).Rat := formGSD_rat hX _ _ (roundPk_ratP _ _ hX)
def ptEv (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) : (ptGSD W ΛM).Ev σ₀ :=
  roundEv σ₀ hσ W.sgTrue (fun d => d.1.N) ΛM.inv
@[reducible] def ptH (hX : X.Ok) : HLat X.K := (ptGSD W ΛM).toH (ptOk W ΛM hX) (ptGSD W ΛM).intDel
theorem ptH_good (hX : X.Ok) : (ptH W ΛM hX).Good :=
  ((ptRat W ΛM hX).posH (ptOk W ΛM hX)).good
    ((ptGSD W ΛM).intDel_isLattice (ptOk W ΛM hX) fun d =>
      rec_delAtr_lattice W.sgTrue (d : DecoSet X.E (R.N R.m - 1) ∅ SG').2.lat)
variable {W ΛM}
def tilR (u : Pr.Word) (d : DecoSet X.E (R.N R.m - 1) ∅ SG') : DecoSet X.E (R.N R.m) (Pr.vT u) Pr.vGs :=
  (DecoSet.tilH (ST := Pr.vT u) (N_m_succ R) (Pr.piT u) d).res hSG
variable (R) in

def extR : UF X.E (R.N R.m - 1) × GLG X.E (R.N R.m - 1) SG' →* UF X.E (R.N R.m) × GLG X.E (R.N R.m) Pr.vGs :=
  MonoidHom.prodMap (extUH (N_m_succ R))
    ((MonoidHom.pi fun w : Pr.vGs => Pi.evalMonoidHom (fun w : SG' => GL (Fin (R.N R.m)) (𝓞 X.E ⧸ w.1.asIdeal))
      ⟨w.1, hSG w.2⟩).comp (extGH (N_m_succ R)))
theorem tilR_smul (hPr : Pr.Ok) (u : Pr.Word) (hpi : ∀ w : SG', Pr.piT u ∉ w.1.asIdeal)
    (a : UF X.E (R.N R.m - 1) × GLG X.E (R.N R.m - 1) SG') (d : DecoSet X.E (R.N R.m - 1) ∅ SG') :
    tilR hSG u (a • d) = extR R hSG a • tilR hSG u d := by
  unfold tilR
  rw [DecoSet.tilH_smul (N_m_succ R) a d (fun P => conj_piT_notMem hPr u P) hpi]
  rfl
theorem rec_extUH_injective {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1) :
    Function.Injective (extUH (E := E) hN) := by
  subst hN
  intro g g' h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  have h1 : (extU g).1 (incl E n y) = (extU g').1 (incl E n y) := by
    have h2 : extU g = extU g' := h
    rw [h2]
  have h3 := congrArg (initL E n) h1
  have e : ∀ γ : UF E n, initL E n ((extU γ).1 (incl E n y)) = γ.1 y := fun γ => by
    show initL E n (extE γ.1 (incl E n y)) = γ.1 y
    rw [initL_extE, initL_incl]
  rwa [e, e] at h3
variable (ΛM) in

def LevExt : Prop := ∀ h : ↥(ΛM.inv).grp, (extR R hSG ((1 : UF X.E (R.N R.m - 1)), h.1)).2 ∈ (Λ R.m).grp
variable {Λ}
def extF (hL : LevExt Λ hSG ΛM) (u : Pr.Word) : (ptGSD W ΛM).G →* (stepGSD W Λ u R.m).G where
  toFun a := ((extR R hSG (a.1, a.2.1)).1, ⟨(extR R hSG (a.1, a.2.1)).2, hL a.2⟩)
  map_one' := by
    apply Prod.ext
    · exact map_one (extUH (N_m_succ R))
    · apply Subtype.ext
      exact congrArg Prod.snd (map_one (extR R hSG))
  map_mul' a b := by
    apply Prod.ext
    · exact map_mul (extUH (N_m_succ R)) a.1 b.1
    · apply Subtype.ext
      exact congrArg Prod.snd (map_mul (extR R hSG) (a.1, a.2.1) (b.1, b.2.1))
theorem tilR_smulF (hPr : Pr.Ok) (u : Pr.Word) (hpi : ∀ w : SG', Pr.piT u ∉ w.1.asIdeal) (hL : LevExt Λ hSG ΛM)
    (a : (ptGSD W ΛM).G) (d : DecoSet X.E (R.N R.m - 1) ∅ SG') :
    tilR hSG u (a • d) = extF hSG hL u a • tilR hSG u d := by
  first
  | exact tilR_smul hSG hPr u hpi (a.1, a.2.1) d
  | exact tilR_smul hSG hPr u hpi _ d
variable (W Λ ΛM) in

def tilCl (u : Pr.Word) (c : (ptGSD W ΛM).Cl) : StCl W Λ u R.m :=
  (stepGSD W Λ u R.m).cls (tilR hSG u ((ptGSD W ΛM).outSec.rep c))
def stabMapR (hPr : Pr.Ok) (u : Pr.Word) (hpi : ∀ w : SG', Pr.piT u ∉ w.1.asIdeal) (hL : LevExt Λ hSG ΛM)
    (c : (ptGSD W ΛM).Cl) :
    MulAction.stabilizer (ptGSD W ΛM).G ((ptGSD W ΛM).outSec.rep c) →* StStab W Λ u R.m (tilCl W Λ hSG ΛM u c) :=
  ((MulAut.conj ((stepGSD W Λ u R.m).outSec.mv (tilR hSG u ((ptGSD W ΛM).outSec.rep c)))⁻¹).toMonoidHom.comp
    ((extF hSG hL u).comp (Subgroup.subtype _))).codRestrict _ (fun s => by
      rw [MulAction.mem_stabilizer_iff]
      show (((stepGSD W Λ u R.m).outSec.mv (tilR hSG u ((ptGSD W ΛM).outSec.rep c)))⁻¹ * extF hSG hL u s.1 *
        ((stepGSD W Λ u R.m).outSec.mv (tilR hSG u ((ptGSD W ΛM).outSec.rep c)))⁻¹⁻¹) •
          (stepGSD W Λ u R.m).outSec.rep (tilCl W Λ hSG ΛM u c) = _
      rw [inv_inv, mul_smul, mul_smul]
      have h1 : (stepGSD W Λ u R.m).outSec.mv (tilR hSG u ((ptGSD W ΛM).outSec.rep c)) •
          (stepGSD W Λ u R.m).outSec.rep (tilCl W Λ hSG ΛM u c) = tilR hSG u ((ptGSD W ΛM).outSec.rep c) :=
        (stepGSD W Λ u R.m).outSec.mv_smul _
      rw [h1, ← tilR_smulF hSG hPr u hpi hL, s.2, inv_smul_eq_iff, h1])
theorem stabMapR_injective (hPr : Pr.Ok) (u : Pr.Word) (hpi : ∀ w : SG', Pr.piT u ∉ w.1.asIdeal) (hL : LevExt Λ hSG ΛM)
    (c : (ptGSD W ΛM).Cl) : Function.Injective (stabMapR hSG hPr u hpi hL c) := by
  intro s s' h
  have h1 := congrArg Subtype.val h
  have h2 : extF hSG hL u s.1 = extF hSG hL u s'.1 := (MulAut.conj _).injective h1
  have h3 : s.1.1 = s'.1.1 := rec_extUH_injective (N_m_succ R) (congrArg Prod.fst h2)
  exact Subtype.ext (formGSD_stab_inj _ _ _ s.2 s'.2 h3)
def pairSemi (σ₀ : X.K →+* ℂ) {n : ℕ} (lam : X.Tau → DomWeight n) (y : VV X.K lam) : VV X.K lam →ₛₗ[σ₀] ℂ where
  toFun x := σ₀ (pairBK lam x y)
  map_add' x x' := by rw [map_add, LinearMap.add_apply, map_add]
  map_smul' a x := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, smul_eq_mul]
variable (W Λ ΛM) in

def lowC (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word) :
    (FrS X σ₀ (R.N R.m) → ℂ) →ₗ[ℂ] (FrS X σ₀ (R.N R.m - 1) → ℂ) :=
  (stepEv W Λ σ₀ hσ u R.m).extend ((ptEv W ΛM σ₀ hσ).ev.comp (brC W u))
variable (W ΛM) in

def periodC (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (hM : (rowGSD W ΛM).Ok) :
    ((ptGSD W ΛM).Cl → FrS X σ₀ (R.N R.m - 1) → ℂ) →ₗ[ℂ] (Fin ((rowGSD W ΛM).hDim hM) → ℂ) →ₗ[ℂ] ℂ :=
  (ptEv W ΛM σ₀ hσ).perCl (ptOk W ΛM hX) fun c a => pairSemi σ₀ W.sgTrue
    ((((rowGSD W ΛM).hB hM a : (rowGSD W ΛM).EqFun) : (rowGSD W ΛM).D → (rowGSD W ΛM).V) ((ptGSD W ΛM).outSec.rep c))
variable (W ΛM) in

def jMC (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (hM : (rowGSD W ΛM).Ok)
    (z : Fin ((rowGSD W ΛM).hDim hM) → ℂ) : (ptGSD W ΛM).Cl → (ptEv W ΛM σ₀ hσ).Y → ℂ :=
  fun c => ∑ a, starRingEnd ℂ (z a) • (ptEv W ΛM σ₀ hσ).sharp (pairSemi σ₀ W.sgTrue
    ((((rowGSD W ΛM).hB hM a : (rowGSD W ΛM).EqFun) : (rowGSD W ΛM).D → (rowGSD W ΛM).V) ((ptGSD W ΛM).outSec.rep c)))
variable (W ΛM) in

def jMCL (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (hM : (rowGSD W ΛM).Ok) :
    (Fin ((rowGSD W ΛM).hDim hM) → ℂ) →ₛₗ[starRingEnd ℂ] ((ptGSD W ΛM).Cl → (ptEv W ΛM σ₀ hσ).Y → ℂ) where
  toFun := jMC W ΛM σ₀ hσ hM
  map_add' z z' := by
    funext c
    simp only [jMC, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' t z := by
    funext c
    simp only [jMC, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
def recPer (hX : X.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word)
    (G : ChainGlob W σ₀) (A : ChainArg W Λ G u) (hM : (rowGSD W ΛM).Ok) : PeriodMap R (recChain hX σ₀ G u A) where
  Mt := Fin ((rowGSD W ΛM).hDim hM) → ℂ
  Wz := (ptGSD W ΛM).Cl → FrS X σ₀ (R.N R.m) → ℂ
  evz := (stepEv W Λ σ₀ hσ u R.m).evAt fun c => tilR hSG u ((ptGSD W ΛM).outSec.rep c)
  Wrow := (ptGSD W ΛM).Cl → FrS X σ₀ (R.N R.m - 1) → ℂ
  lowerMap := LinearMap.pi fun c => lowC W Λ ΛM σ₀ hσ u ∘ₗ LinearMap.proj c
  period := periodC W ΛM hX σ₀ hσ hM
structure ThArg (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (u : Pr.Word) where

  beOn : X.Tau → ℝ
  beOn_nonneg : ∀ τ, 0 ≤ beOn τ

  thN : ∀ i, (X.K →+* ℂ) → StCl W Λ u i → StCl W Λ u (i + 1) → ℝ
  thN_nonneg : ∀ i s L L', 0 ≤ thN i s L L'

  thFree : ∀ i, (X.K →+* ℂ) → StCl W Λ u i → StCl W Λ u (i + 1) → ℝ
  thFree_nonneg : ∀ i s L L', 0 ≤ thFree i s L L'
def recXp (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word)
    (G : ChainGlob W σ₀) (A : ChainArg W Λ G u) (hM : (rowGSD W ΛM).Ok) (hpi : ∀ w : SG', Pr.piT u ∉ w.1.asIdeal) (hL : LevExt Λ hSG ΛM)
    (Th : ThArg W Λ u) : XpArg σ₀ (recChain hX σ₀ G u A) (recPer hSG hX σ₀ hσ u G A hM) where
  clsP := (ptGSD W ΛM).Cl
  clsPFin := (ptOk W ΛM hX).fintypeCl
  stabilizer₂ := fun c => MulAction.stabilizer (ptGSD W ΛM).G ((ptGSD W ΛM).outSec.rep c)
  stabPGrp := fun _ => inferInstance
  stabPFin := fun _ => (ptOk W ΛM hX).fin_stab _
  til := tilCl W Λ hSG ΛM u
  stabMap := stabMapR hSG hPr u hpi hL
  stabMap_inj := stabMapR_injective hSG hPr u hpi hL
  evz_til := fun φ ψ h => by
    funext c
    show (stepEv W Λ σ₀ hσ u R.m).trPt _ (φ (tilCl W Λ hSG ΛM u c)) = (stepEv W Λ σ₀ hσ u R.m).trPt _ (ψ (tilCl W Λ hSG ΛM u c))
    rw [h c]
  ptC := (ptEv W ΛM σ₀ hσ).Fi
  ipP := (ptEv W ΛM σ₀ hσ).ipCl (ptOk W ΛM hX)
  ptLat := ptH W ΛM hX
  ptLat_good := ptH_good W ΛM hX
  ptEmb := (ptEv W ΛM σ₀ hσ).emb
  ptEmb_basis := ⟨(ptEv W ΛM σ₀ hσ).emb_li (ptOk W ΛM hX) _ ((ptGSD W ΛM).hB (ptOk W ΛM hX)).linearIndependent,
    (ptEv W ΛM σ₀ hσ).span_basis _⟩
  ptEmb_norm := fun x => (ptEv W ΛM σ₀ hσ).norm_ipCl (ptOk W ΛM hX) (ptRat W ΛM hX) hσ x
  beOn := Th.beOn
  beOn_nonneg := Th.beOn_nonneg
  thN := Th.thN
  thN_nonneg := Th.thN_nonneg
  thFree := Th.thFree
  thFree_nonneg := Th.thFree_nonneg
end Xp
section Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}
end Ker
section Fam
variable {K : Type} [Field K] [NumberField K] [StarRing K]
@[reducible] def cplGSD {S : GSD K} (Y : Cpl S) : GSD K where
  G := S.G
  D := Y.Pts
  V := S.V
  ιV := S.ιV
  bV := S.bV
  pair := S.pair
  ρ := S.ρ
  Nab p := S.Nab p.1.1
  Del p := S.Del p.1.1
variable {X : Fields} {R : Ranks}
def sSharpH (hc : X.Tau → HCParam R) (i : ℕ) (τ : X.Tau) : ℤ := ⌊sExp' R ((RowPar.of (hc τ)).eAt i) (i + 1)⌋
def sDivH (hc : X.Tau → HCParam R) (i : ℕ) (τ : X.Tau) : ℤ := ⌊sExp R ((RowPar.of (hc τ)).eAt i) (i + 1)⌋
variable (R) in

structure ChainArgF (F : ℕ → GFam X.K) (σ₀ : X.K →+* ℂ) where
  rhoDet : ∀ i, (F i).Cl → ℂ
  rhoDet' : ∀ i, (F (i + 1)).Cl → ℂ
  rho_norm : ∀ i, i < R.m → ∀ c, ‖rhoDet i c‖ = 1
  rho'_norm : ∀ i, i < R.m → ∀ c, ‖rhoDet' i c‖ = 1
  unf : ∀ i, (F i).Cl → (F (i + 1)).Cl → ((FrS X σ₀ (R.N i) → ℂ) →ₗ[ℂ] (FrS X σ₀ (R.N (i + 1)) → ℂ))
def recChainF (hc : X.Tau → HCParam R) (F : ℕ → GFam X.K) (hF : ∀ j, (F j).Ok) (σ₀ : X.K →+* ℂ)
    (D : ℕ) (hD : 0 < D) (hdvd : ∀ j, j ≤ R.m → ∀ c : (F j).Cl, Nat.card (FamStab (F j) c) ∣ D)
    (A : ChainArgF R F σ₀) : ColumnChain R X.Tau hc where
  cls := fun i => (F i).Cl
  clsFin := fun i => (hF i).fintypeCl
  stab := fun i c => FamStab (F i) c
  stabGrp := fun _ _ => inferInstance
  stabFin := fun i c => (hF i c.1).fin_stab _
  DGam := D
  DGam_pos := hD
  dvd_DGam := hdvd
  Y := fun i => FrS X σ₀ (R.N i)
  de := fun _ y τ => deFr y τ
  de_ne := fun _ y τ => (y.2 τ).ne_zero
  rhoDet := A.rhoDet
  rhoDet' := A.rhoDet'
  rho_norm := A.rho_norm
  rho'_norm := A.rho'_norm
  unf := A.unf
  sSharp := sSharpH hc
  sSharp_eq := fun i h τ => by
    obtain ⟨a, ha⟩ := (rec_sInt R (hc τ) ⟨i, h⟩).2
    have e : (RowPar.of (hc τ)).eAt i = (hc τ).e ⟨i, h⟩ := by
      unfold RowPar.eAt
      rw [dif_pos h]
      rfl
    unfold sSharpH
    rw [e]
    simp only at ha
    rw [ha, Int.floor_intCast]
  sDiv := sDivH hc
  sDiv_eq := fun i h τ => by
    obtain ⟨a, ha⟩ := (rec_sInt R (hc τ) ⟨i, h⟩).1
    have e : (RowPar.of (hc τ)).eAt i = (hc τ).e ⟨i, h⟩ := by
      unfold RowPar.eAt
      rw [dif_pos h]
      rfl
    unfold sDivH
    rw [e]
    simp only at ha
    rw [ha, Int.floor_intCast]
end Fam
section NonDeg
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}
end NonDeg
section Ram
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}
end Ram
section All
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}
  {SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (hSG : Pr.vGs ⊆ SG') {ΛM : LevFam X.E X.K (R.N R.m - 1) SG'}
def recFormsX (hX : X.Ok) (hPr : Pr.Ok) (hf : X.f = R.f) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
    (u : Pr.Word) (G : ChainGlob W σ₀) (A : ChainArg W Λ G u) (Ps : CharT X Pr) (hPs : Ps.Ok) (hfree : (stepGSD W Λ u 0).Free) (N : AtTNum)
    (Pl : Rows.Places X.K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 X.K)) (hM : (rowGSD W ΛM).Ok)
    (hpi : ∀ w : SG', Pr.piT u ∉ w.1.asIdeal) (hL : LevExt Λ hSG ΛM) (Th : ThArg W Λ u) :
    MemberForms X.K σ₀ Pl X.Tau (W.hc u) (recChain hX σ₀ G u A) (recAtT hX hPr hf σ₀ hσ u G A Ps hPs hfree N)
      (recPer hSG hX σ₀ hσ u G A hM) :=
  recForms hX hPr hf σ₀ hσ u G A Ps hPs hfree N Pl pw (recPer hSG hX σ₀ hσ u G A hM) (recXp hSG hX hPr σ₀ hσ u G A hM hpi hL Th)
def recMember (hX : X.Ok) (hPr : Pr.Ok) (hf : X.f = R.f) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
    (u : Pr.Word) (G : ChainGlob W σ₀) (A : ChainArg W Λ G u) (Ps : CharT X Pr) (hPs : Ps.Ok) (hfree : (stepGSD W Λ u 0).Free) (N : AtTNum)
    (hM : (rowGSD W ΛM).Ok) : Member R X.Tau (W.hc u) where
  C := recChain hX σ₀ G u A
  A := recAtT hX hPr hf σ₀ hσ u G A Ps hPs hfree N
  P := recPer hSG hX σ₀ hσ u G A hM
variable (W Λ) in

def recClsLat (u : Pr.Word) (i : ℕ) (c : StCl W Λ u i) : Submodule (𝓞 X.E) (Sp X.E (R.N i)) :=
  (repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).1.L
end All
section Mink
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}
variable {σ₀ : X.K →+* ℂ}
def TwMink (G : ChainGlob W σ₀) : Prop := twDGam G ∣ minkM (2 * X.f * R.N R.m)
end Mink
section FrmMink
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoF X.E n ST SG Q)) (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q)
end FrmMink
section TwMinkS
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {σ₀ : X.K →+* ℂ}
end TwMinkS
end Formalism.L2.Col


