-- Prove2me | solution 1 for GlobalTheory.PendOf.SecProof.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:12:13.032621+00:00
-- url     : https://prove2.me/submissions/158cf55d-b4bf-41c3-8645-f67b7394031a

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionToPointEigenspaces
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHecke
import Theorems.hex_6b.hex_25.Thm_P2M_GlobalTheory_PendOf_SecProof_finrank_iSup_le_sum__e456d80bf948
import Theorems.hex_90.hex_45.Thm_GlobalTheory_PendOf_SecProof_exists_ext_dual
import Theorems.hex_3d.hex_fe.Thm_GlobalTheory_PendOf_SecProof_typeV_le_ker
import Theorems.hex_ed.hex_82.Thm_GlobalTheory_PendOf_SecProof_typeV_le_typeSum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_f9.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_EigSpan_holds
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6f.hex_c2.Thm_GlobalTheory_EtaJoin_TypeTieProof_heckeEig_iSupIndep
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.NG.epsMap_apply
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.SecProof
open GlobalTheory.EtaJoin.TypeTieProof Formalism.L2.NG Formalism.AUTREP ReciprocityTheory.Aut
set_option maxHeartbeats 1600000
namespace GlobalTheory.PendOf.SecProof
theorem _root_.solution : ∀ (D : D7) (M : MtFam D) (i : D.nd.Loc), HeckeTied D M → HeckeRational D M → AVTied D M →
    GlobalTheory.EtaJoin.SplitUnif D → GlobalTheory.EtaJoin.HeckeScalar M i → Nonempty (Sec D i) := by
  intro D M i HT HR AV _ HS
  classical
  let E := heckeEig (D.nd.T i) (D.nd.act i)
  have hint : DirectSum.IsInternal E :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨heckeEig_iSupIndep _ _ (D.nd.T_sep i), Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.EigSpan_holds D.nd i⟩
  let v := fun x => Module.Free.chooseBasis (FractionRing (D.nd.O i)) (E x)
  let bW := hint.collectedBasis v
  let ι := ioC (D := D) i

  let πh : TensorProduct (D.nd.O i) (FractionRing (D.nd.O i)) (D.nd.Mt i) →+
      ((Σ x, Module.Free.ChooseBasisIndex (FractionRing (D.nd.O i)) (E x)) → ℂ) :=
    { toFun := fun u k => ι (bW.repr u k)
      map_zero' := by funext k; simp
      map_add' := fun u u' => by funext k; simp }
  have hπ : ∀ u k, πh u k = ι (bW.repr u k) := fun _ _ => rfl
  have hπs : ∀ (c : FractionRing (D.nd.O i)) u, πh (c • u) = ι c • πh u := fun c u => by
    funext k
    simp only [hπ, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply]
  have hext : ∀ k : (Σ x, Module.Free.ChooseBasisIndex (FractionRing (D.nd.O i)) (E x)),
      ∃ Ψ : D.what₂.Mt (D.nd.mu i) (D.nd.j i) →ₗ[ℂ] ℂ,
        ∀ y, Ψ (D.what₂.jMt _ _ y) = ioC i (bW.coord k (D.nd.prMt i y)) := fun k => exists_ext_dual i _
  choose Ψ hΨ using hext
  let p : D.what₂.Mt (D.nd.mu i) (D.nd.j i) →ₗ[ℂ]
      ((Σ x, Module.Free.ChooseBasisIndex (FractionRing (D.nd.O i)) (E x)) → ℂ) := LinearMap.pi Ψ
  have hpj : ∀ y, p (D.what₂.jMt _ _ y) = πh (D.nd.prMt i y) := fun y => by
    funext k
    simp only [p, LinearMap.pi_apply, hΨ, hπ, Module.Basis.coord_apply]
    rfl

  have hkey : ∀ P z, z ∈ D.naut.typeV i P → ∀ k : (Σ x, Module.Free.ChooseBasisIndex (FractionRing (D.nd.O i)) (E x)),
      D.naut.ptV i P ≠ some k.1 → p z k = 0 := by
    intro P z hz k hk
    have h0 : ∀ x, x ≠ k.1 → ∀ u ∈ heckeEig (D.nd.T i) (D.nd.act i) x, bW.coord k u = 0 := by
      intro x hx u hu
      rw [Module.Basis.coord_apply]
      exact hint.collectedBasis_repr_of_mem_ne v hx hu
    exact typeV_le_ker i HT HR AV HS k.1 (bW.coord k) h0 (Ψ k) (hΨ k) P hk hz
  have hsum : ∀ (o : Option (D.nd.X i)) k, o ≠ some (Sigma.fst k) →
      typeSum D i o ≤ LinearMap.ker ((LinearMap.proj k) ∘ₗ p) := by
    intro o k hok
    refine iSup₂_le fun P hP z hz => ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply]
    exact hkey P z hz k (by rw [show D.naut.ptV i P = o from hP]; exact hok)
  have hnone : ∀ z ∈ typeSum D i none, p z = 0 := fun z hz => by
    funext k
    have := hsum none k (by simp) hz
    rwa [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply] at this

  let G : Submodule ℂ (D.what₂.Mt (D.nd.mu i) (D.nd.j i)) := ⨆ x, typeSum D i (some x)
  have hGtop : G ⊔ typeSum D i none = ⊤ := by
    rw [eq_top_iff, ← D.naut.typeV_top i]
    refine iSup_le fun P => ?_
    rcases h : D.naut.ptV i P with _ | x
    · exact le_sup_of_le_right (h ▸ typeV_le_typeSum D i P)
    · exact le_sup_of_le_left (le_iSup_of_le x (h ▸ typeV_le_typeSum D i P))

  have hπr : ∀ u, πh u ∈ LinearMap.range p := by
    intro u
    have hu : u ∈ Submodule.span (FractionRing (D.nd.O i)) (Set.range (D.nd.prMt i)) := by
      rw [D.nd.prMt_span i]; exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact ⟨_, hpj y⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
    | smul c a _ ha => rw [hπs]; exact Submodule.smul_mem _ _ ha
  have hrange : LinearMap.range p = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℂ _).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have : πh (bW k) = Pi.basisFun ℂ _ k := by
      funext k'
      rw [hπ, Module.Basis.repr_self, Pi.basisFun_apply]
      by_cases hk : k' = k
      · subst hk; simp
      · simp [Finsupp.single_apply, Pi.single_apply, hk, Ne.symm hk]
    rw [← this]
    exact hπr _
  let q := p ∘ₗ G.subtype
  have hqs : Function.Surjective q := by
    intro f
    obtain ⟨z, rfl⟩ := LinearMap.range_eq_top.1 hrange f
    have hz : z ∈ G ⊔ typeSum D i none := by rw [hGtop]; exact Submodule.mem_top
    obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.1 hz
    exact ⟨⟨a, ha⟩, by simp [q, map_add, hnone n hn]⟩
  have hdim : finrank ℂ G ≤ Fintype.card (Σ x, Module.Free.ChooseBasisIndex (FractionRing (D.nd.O i)) (E x)) := by
    refine (finrank_iSup_le_sum' _).trans (le_of_eq ?_)
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := D.naut.eig_dim i x
    rw [NData.mult, heckeMult] at h1
    rw [← Module.finrank_eq_card_chooseBasisIndex]
    exact h1.symm
  have hfr : finrank ℂ G = finrank ℂ ((Σ x, Module.Free.ChooseBasisIndex (FractionRing (D.nd.O i)) (E x)) → ℂ) := by
    refine le_antisymm ?_ ?_
    · rw [Module.finrank_fintype_fun_eq_card]; exact hdim
    · have := LinearMap.finrank_range_le q
      rwa [LinearMap.range_eq_top.2 hqs, finrank_top] at this
  have hqi : Function.Injective q := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).2 hqs
  have hkerG : ∀ z, p z = 0 → z ∈ typeSum D i none := by
    intro z hz
    have hz' : z ∈ G ⊔ typeSum D i none := by rw [hGtop]; exact Submodule.mem_top
    obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.1 hz'
    have hpa : q ⟨a, ha⟩ = q 0 := by
      rw [map_zero]
      show p a = 0
      rw [map_add, hnone n hn, add_zero] at hz
      exact hz
    have := congrArg Subtype.val (hqi hpa)
    simp only [Submodule.coe_zero] at this
    rw [this, zero_add]; exact hn
  let e := LinearEquiv.ofBijective q ⟨hqi, hqs⟩
  have hpe : ∀ f, p (e.symm f : D.what₂.Mt (D.nd.mu i) (D.nd.j i)) = f := fun f => e.apply_symm_apply f
  let Φ : TensorProduct (D.nd.O i) (KK D.nd i) (D.nd.Mt i) →+ D.what₂.Mt (D.nd.mu i) (D.nd.j i) :=
    (G.subtype ∘ₗ e.symm.toLinearMap).toAddMonoidHom.comp πh
  have hΦ : ∀ u, Φ u = (e.symm (πh u) : D.what₂.Mt (D.nd.mu i) (D.nd.j i)) := fun _ => rfl
  refine ⟨⟨Φ, ?_, ?_, ?_, ?_⟩⟩
  ·
    refine (injective_iff_map_eq_zero Φ).2 fun u hu => ?_
    rw [hΦ] at hu
    have h1 : e.symm (πh u) = 0 := Subtype.ext hu
    have h2 : πh u = 0 := by simpa using congrArg e h1
    refine bW.repr.injective (Finsupp.ext fun k => ?_)
    have h3 := congrFun h2 k
    rw [hπ] at h3
    simpa using (map_eq_zero_iff ι ι.injective).1 h3
  ·
    intro c u
    rw [hΦ, hΦ, hπs, map_smul, Submodule.coe_smul]
    rfl
  ·
    intro x u hu
    rw [hΦ]
    set g := e.symm (πh u) with hg
    have hpg : p (g : D.what₂.Mt (D.nd.mu i) (D.nd.j i)) = πh u := hpe _
    have hGle : G ≤ typeSum D i (some x) ⊔ ⨆ (x') (_ : x' ≠ x), typeSum D i (some x') := by
      refine iSup_le fun x' => ?_
      by_cases hx : x' = x
      · subst hx; exact le_sup_left
      · exact le_sup_of_le_right (le_biSup (fun x' => typeSum D i (some x')) hx)
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 (hGle g.2)
    have hcG : c ∈ G := by
      refine (iSup₂_le fun x' _ => le_iSup (fun x => typeSum D i (some x)) x') hc
    have hpc : p c = 0 := by
      funext k
      by_cases hk : k.1 = x
      · have hle : (⨆ (x') (_ : x' ≠ x), typeSum D i (some x')) ≤ LinearMap.ker ((LinearMap.proj k) ∘ₗ p) :=
          iSup₂_le fun x' hx' => hsum (some x') k (by rw [hk]; simpa using hx')
        have := hle hc
        rwa [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply] at this
      · have h1 := hsum (some x) k (by simpa using Ne.symm hk) ha
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply] at h1
        have h2 : p (g : D.what₂.Mt (D.nd.mu i) (D.nd.j i)) k = 0 := by
          rw [hpg, hπ, show bW.repr u k = 0 from hint.collectedBasis_repr_of_mem_ne v (Ne.symm hk) hu, map_zero]
        rw [← hac, map_add, Pi.add_apply, h1, zero_add] at h2
        simpa using h2
    have hc0 : c = 0 := by
      have := congrArg Subtype.val (hqi (a₁ := ⟨c, hcG⟩) (a₂ := 0) (by
        rw [map_zero]; exact hpc))
      simpa using this
    rw [← hac, hc0, add_zero]
    exact ha
  ·
    intro y
    refine hkerG _ ?_
    rw [map_sub, hΦ, hpe, hpj, sub_self]
end GlobalTheory.PendOf.SecProof
