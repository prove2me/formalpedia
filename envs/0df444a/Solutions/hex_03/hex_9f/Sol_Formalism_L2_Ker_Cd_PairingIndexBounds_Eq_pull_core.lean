-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.pull_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T14:18:52.719984+00:00
-- url     : https://prove2.me/submissions/eadd6348-8691-4fc6-b471-8c6fc5fc0d8f

import Definitions.hex_4b.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_GMConjTranspose
import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat
import Theorems.hex_f4.hex_3c.Thm_P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Hf_eq__4199ced65ad3
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a6.hex_e2.Thm_Formalism_L2_Ker_Cd_formV_herm
import Theorems.hex_28.hex_60.Thm_Formalism_L2_Ker_formV_herm
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_85.hex_29.Thm_Formalism_L2_Th1_H_interClass
import Theorems.hex_c5.hex_52.Thm_Formalism_L2_Th1_H_pullOpU
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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


section
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : Car}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
private theorem pull_core_lemma {V : Type} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (α : V → ℂ)
    (φ : V ≃ₗ[ℂ] V) (hI : IsIsom H H (φ : V →ₗ[ℂ] V)) (hα : ∀ x, α (φ x) = α x)
    (Λ₁ Λ₂ : AddSubgroup V) (G : V → ℂ)
    (hcl : ∀ x ∈ Λ₂, ∀ y ∈ Λ₂, y ∈ Λ₁ → ∀ z, α (x + y) * opU H (x + y) G z = α x * opU H x G z) (z : V) :
    (((Real.sqrt ((Λ₁.addSubgroupOf Λ₂).index : ℝ)) : ℂ))⁻¹ *
        ∑ᶠ q : Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂, α ↑(Quotient.out q) * opU H ↑(Quotient.out q) G (φ.symm z) =
      (((Real.sqrt (((imgLat (φ : V →ₗ[ℂ] V) Λ₁).addSubgroupOf (imgLat (φ : V →ₗ[ℂ] V) Λ₂)).index : ℝ)) : ℂ))⁻¹ *
        ∑ᶠ q : imgLat (φ : V →ₗ[ℂ] V) Λ₂ ⧸ (imgLat (φ : V →ₗ[ℂ] V) Λ₁).addSubgroupOf (imgLat (φ : V →ₗ[ℂ] V) Λ₂),
          α ↑(Quotient.out q) * opU H ↑(Quotient.out q) (pullInv φ G) z := by
  have hmem : ∀ (Λ : AddSubgroup V) (a : V), φ a ∈ imgLat (φ : V →ₗ[ℂ] V) Λ ↔ a ∈ Λ := fun Λ a =>
    AddSubgroup.mem_map_iff_mem (f := (φ : V →ₗ[ℂ] V).toAddMonoidHom) φ.injective
  let e0 : Λ₂ ≃ imgLat (φ : V →ₗ[ℂ] V) Λ₂ := Equiv.subtypeEquiv φ.toEquiv (fun a => (hmem Λ₂ a).symm)
  have hrelq : ∀ a b : Λ₂, (-a + b ∈ Λ₁.addSubgroupOf Λ₂ ↔
      -(e0 a) + e0 b ∈ (imgLat (φ : V →ₗ[ℂ] V) Λ₁).addSubgroupOf (imgLat (φ : V →ₗ[ℂ] V) Λ₂)) := by
    intro a b
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    have h5 : ((-(e0 a) + e0 b : imgLat (φ : V →ₗ[ℂ] V) Λ₂) : V) = φ ((-a + b : Λ₂) : V) := by
      simp [e0]
    rw [h5, hmem]
  let e : (Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂) ≃ (imgLat (φ : V →ₗ[ℂ] V) Λ₂ ⧸
      (imgLat (φ : V →ₗ[ℂ] V) Λ₁).addSubgroupOf (imgLat (φ : V →ₗ[ℂ] V) Λ₂)) :=
    Quotient.congr e0 (fun a b => by
      rw [QuotientAddGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
      exact hrelq a b)
  have hidx : (Λ₁.addSubgroupOf Λ₂).index =
      ((imgLat (φ : V →ₗ[ℂ] V) Λ₁).addSubgroupOf (imgLat (φ : V →ₗ[ℂ] V) Λ₂)).index := Nat.card_congr e
  rw [hidx]
  congr 1
  rw [← finsum_comp_equiv e]
  apply finsum_congr
  intro q
  have hq : e q = QuotientAddGroup.mk (e0 (Quotient.out q)) := by
    conv_lhs => rw [← QuotientAddGroup.out_eq' q]
    rfl
  have hrel := QuotientAddGroup.eq.mp ((QuotientAddGroup.out_eq' (e q)).trans hq)
  rw [AddSubgroup.mem_addSubgroupOf] at hrel
  obtain ⟨x, hφx⟩ : ∃ x, φ x = ↑(Quotient.out (e q)) := ⟨_, φ.apply_symm_apply _⟩
  have hxΛ : x ∈ Λ₂ := by
    rw [← hmem, hφx]
    exact (Quotient.out (e q)).2
  have hy : x - ↑(Quotient.out q) ∈ Λ₁ := by
    have h3 : φ (-(x - ↑(Quotient.out q))) ∈ imgLat (φ : V →ₗ[ℂ] V) Λ₁ := by
      convert hrel using 1
      simp [e0, hφx]
      abel
    rwa [hmem, neg_mem_iff] at h3
  rw [← hφx, hα, ← pullOpU V H φ hI x G z]
  simp only [pullInv]
  have h4 := hcl (↑(Quotient.out q)) (Quotient.out q).2 (x - ↑(Quotient.out q))
    (sub_mem hxΛ (Quotient.out q).2) hy (φ.symm z)
  have h6 : (↑(Quotient.out q) : V) + (x - ↑(Quotient.out q)) = x := by abel
  rw [h6] at h4
  exact h4.symm
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
end
end

set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : Car}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
theorem _root_.solution {B : Cd.Base D cc δ} (hL : B.LatAll) {N N' : ℕ} (φ : TaylorLogMetric.VC D N N' ≃ₗ[ℂ] TaylorLogMetric.VC D N N')
    (hI : IsIsom (Ker.formV (TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂) D.what₂.Tau N N')
      (Ker.formV (TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂) D.what₂.Tau N N') (φ : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N'))
    (hα : ∀ x, TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ) (φ x) = TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ) x)
    {L L₁ M M₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' L₁' M' M₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (a1 : TaylorLogMetric.admitted D N N' L L') (a2 : TaylorLogMetric.admitted D N N' L₁ L₁')
    (i1 : imgLat (φ : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N') (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L L') = TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) M M')
    (i2 : imgLat (φ : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N') (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L₁ L₁') =
      TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) M₁ M₁')
    (G : TaylorLogMetric.VC D N N' → ℂ) (hG : G ∈ TaylorLogMetric.Th D (TaylorLogMetric.tor0 D cc δ) L L') :
    pullInv φ G ∈ TaylorLogMetric.Th D (TaylorLogMetric.tor0 D cc δ) M M' ∧
      pullInv φ (TaylorLogMetric.Iop D (TaylorLogMetric.tor0 D cc δ) (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L L') (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L₁ L₁') G) =
        TaylorLogMetric.Iop D (TaylorLogMetric.tor0 D cc δ) (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) M M') (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) M₁ M₁') (pullInv φ G) := by
  have hUo : ∀ (x : TaylorLogMetric.VC D N N') (F : TaylorLogMetric.VC D N N' → ℂ) (z : TaylorLogMetric.VC D N N'),
      TaylorLogMetric.U D (TaylorLogMetric.tor0 D cc δ) x F z =
        opU (Ker.formV (TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂) D.what₂.Tau N N') x F z := by
    intro x F z
    simp only [TaylorLogMetric.U, opU, Hf_eq']
  have hG1 : Differentiable ℂ G := hG.1
  have hG2 : ∀ x ∈ TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L L', ∀ z,
      TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ) x * TaylorLogMetric.U D (TaylorLogMetric.tor0 D cc δ) x G z = G z := hG.2
  simp only [TaylorLogMetric.Th]
  rw [← i1, ← i2]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hG1.comp (LinearMap.toContinuousLinearMap (φ.symm : TaylorLogMetric.VC D N N' →ₗ[ℂ] TaylorLogMetric.VC D N N')).differentiable
  · rintro _ ⟨y, hy, rfl⟩ z
    change TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ) (φ y) * TaylorLogMetric.U D (TaylorLogMetric.tor0 D cc δ) (φ y) (pullInv φ G) z = pullInv φ G z
    rw [hα, hUo, ← pullOpU _ _ φ hI y G z]
    simp only [pullInv]
    rw [← hUo]
    exact hG2 y hy _
  · funext z
    have hsemi := (hL.1 N N' L₁ L₁' a2).2
    have hfix : G ∈ fixedBy (Ker.formV (TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂) D.what₂.Tau N N')
        (TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ)) (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L L') := by
      intro x hx z
      rw [← hUo]
      exact hG2 x hx z
    have hcl := interClass (TaylorLogMetric.VC D N N') (Ker.formV (TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂) D.what₂.Tau N N')
      (formV_herm _ _ _ _) (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L L') (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L₁ L₁')
      (TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ)) hsemi G hfix
    simp only [TaylorLogMetric.Iop, hUo]
    exact pull_core_lemma _ _ φ hI hα _ _ G hcl z
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
