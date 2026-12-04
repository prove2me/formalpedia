-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.frameFix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:39:01.863028+00:00
-- url     : https://prove2.me/submissions/77368f6b-5428-4424-8811-b89482af0932

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_71.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActFrame
import Theorems.hex_e8.hex_a6.Thm_Formalism_L2_SG_Pf_Act_frame_mapLF
import Theorems.hex_7f.hex_36.Thm_Formalism_L2_SG_Pf_Act_zt_mapLF
import Theorems.hex_4c.hex_c3.Thm_Formalism_L2_SG_Pf_Act_Xflag_mapLF
import Theorems.hex_d9.hex_fe.Thm_Formalism_L2_SG_Pf_Act_z_mapLF
import Theorems.hex_29.hex_9d.Thm_Formalism_L2_SG_Pf_Act_one_mem_NLam
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_4e.hex_1d.Thm_Formalism_L2_SG_Pf_Act_flagG_ext
import Theorems.hex_d1.hex_3a.Thm_Formalism_L2_SG_Pf_Act_frame_witt
import Theorems.hex_c7.hex_76.Thm_Formalism_L2_SG_Pf_Act_gmap_lequiv
import Theorems.hex_41.hex_10.Thm_Formalism_L2_SG_Pf_Act_lequiv_e
import Theorems.hex_3c.hex_44.Thm_Formalism_L2_SG_Pf_Act_lequiv_isom
import Theorems.hex_f6.hex_cc.Thm_Formalism_L2_SG_Pf_Act_lmap_perp
import Theorems.hex_15.hex_6f.Thm_Formalism_L2_SG_Pf_XLam_mapL
import Theorems.hex_5a.hex_2a.Thm_Formalism_L2_SG_Pf_XS_mapFlag
import Theorems.hex_a9.hex_db.Thm_Formalism_L2_SG_Pf_Xsp_mapL
import Theorems.hex_22.hex_48.Thm_Formalism_L2_SG_Pf_gmap_apply_mem
import Theorems.hex_d0.hex_13.Thm_Formalism_L2_SG_Pf_gmap_inv_gmap
import Theorems.hex_b4.hex_69.Thm_Formalism_L2_SG_Pf_gmap_mul_sat
import Theorems.hex_a4.hex_ee.Thm_Formalism_L2_SG_Saturated_latSpan_aaS
import Theorems.hex_0c.hex_c5.Thm_Formalism_L2_SG_TermDef_one_mem_NLam
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0e.hex_77.Thm_P2M_Formalism_L2_SG_Pf_Xa_r__bfda22a3310e
import Theorems.hex_86.hex_15.Thm_P2M_Formalism_L2_SG_Pf_mem_orth__87c6f3b26d72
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution (Y : Full X) {u u' : D.what₂.Word}
    (s : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
    (y : TermDef.Carrier (TermDef.PD D s.lam (lf D (X.Fu u)) u')) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hP : IsPair s.lam (lf D (X.Fu u)) s.frame y.1 β (gS D)) :
    ∃ μ : (VS D).V ≃ₗ[D.host.E] (VS D).V, μ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ Formalism.HermitianLatticesTheory.gmap μ s.lam' = s.lam' ∧
      (∀ x ∈ Xsp (lf D (X.Fu u')), μ x ∈ Xsp (lf D (X.Fu u'))) ∧
      (∀ x ∈ orth (VS D) (Xsp (lf D (X.Fu u'))), μ x - x ∈ Xsp (lf D (X.Fu u'))) ∧
      TermDef.DCRel s.lam (lf D (X.Fu u)) y.1 (mapLF (β * s.lin * μ) (lf D (X.Fu u'))) := by
  obtain ⟨⟨hβi, hβΛ⟩, hβX, hβz, -⟩ := hP
  have hγi : s.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := s.rep.2.2.1
  have hγΛ : Formalism.HermitianLatticesTheory.gmap s.lin s.lam' = s.lam := s.rep.2.2.2.1
  obtain ⟨⟨hyz, hyzt⟩, -, hyOK⟩ := y.2
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = β * s.lin := ⟨_, rfl⟩
  have hψ : ψ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := by rw [hψdef]; exact mul_mem hβi hγi
  have hψΛ : Formalism.HermitianLatticesTheory.gmap ψ s.lam' = s.lam := by rw [hψdef, gmap_mul_sat, hγΛ, hβΛ]
  have hψΛ' : Formalism.HermitianLatticesTheory.gmap ψ⁻¹ s.lam = s.lam' := by rw [← hψΛ, gmap_inv_gmap]

  have hfl : ∀ j, (Xflag (lf D (X.Fu u')) j).map (ψ : (VS D).V →ₗ[D.host.E] (VS D).V) = Xflag y.1 j := by
    intro j
    have h1 : Submodule.map (β : (VS D).V →ₗ[D.host.E] (VS D).V) (Xflag (mapLF s.lin (lf D (X.Fu u'))) j) =
        Xflag y.1 j := hβX j
    have h2 := Xflag_mapLF hγi (X.Fu u') j
    rw [hψdef]
    exact (Submodule.map_comp (s.lin : (VS D).V →ₗ[D.host.E] (VS D).V) (β : (VS D).V →ₗ[D.host.E] (VS D).V) _).trans
      ((congrArg (Submodule.map (β : (VS D).V →ₗ[D.host.E] (VS D).V)) h2.symm).trans h1)
  have hzψ : ψ (X.Fu u').z = y.1.fl.z := by
    have h1 : β (mapLF s.lin (lf D (X.Fu u'))).fl.z = y.1.fl.z := hβz
    rw [z_mapLF hγi] at h1
    rw [hψdef]; exact h1
  have hyE : ∀ a, ψ.symm (y.1.fl.e a) ∈ Submodule.span D.host.E (Set.range (X.Fu u').e) := by
    intro a
    have h1 : y.1.fl.e a ∈ Xflag y.1 D.R.rS := Submodule.subset_span ⟨a, a.2, rfl⟩
    rw [← hfl] at h1
    obtain ⟨w, hw, hwe⟩ := h1
    have : ψ.symm (y.1.fl.e a) = w := by rw [← hwe]; simp
    rw [this]
    have hXr : Xflag (lf D (X.Fu u')) D.R.rS = (X.Fu u').X := Xa_r' (X.Fu u')
    rw [hXr] at hw
    exact hw

  set F2 := Formalism.L2.SG.Saturated.mapFlag ψ⁻¹ (inv_mem hψ) y.1.fl with hF2
  have hT0 : ((Tu D u' : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (D.mem u').A.T_prime.ne_zero
  obtain ⟨δ, hδi, hδe, hδz⟩ := frame_witt hT0 (X.Fu u') F2
  have hδe' : ∀ a, δ ((X.Fu u').e a) = ψ.symm (y.1.fl.e a) := hδe
  have hδz' : δ (X.Fu u').z = (X.Fu u').z := by
    rw [hδz]
    show ψ.symm y.1.fl.z = (X.Fu u').z
    rw [← hzψ, LinearEquiv.symm_apply_apply]
  have hXδ : ∀ x ∈ Submodule.span D.host.E (Set.range (X.Fu u').e), δ x ∈ Submodule.span D.host.E (Set.range (X.Fu u').e) := by
    intro x hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun D.host.E).1 hx
    rw [map_sum]
    exact Submodule.sum_mem _ fun a _ => by rw [map_smul, hδe']; exact Submodule.smul_mem _ _ (hyE a)

  obtain ⟨f, L, hff, hef, hLp, hzL, hsplit⟩ := Y.split u' s.lam' s.mem'
  have hee := (X.Fu u').e_iso
  obtain ⟨-, ⟨-, hunΛ', -, -⟩, hXΛ'⟩ := (Y.rowsOK u').1 s.lam' s.mem'

  have hF2eq : Formalism.L2.SG.Saturated.mapFlag δ hδi (X.Fu u') = F2 := flagG_ext (funext hδe) hδz
  have hXSy : XLam s.lam y.1 = XS D y.1.fl := hyOK.2
  have hXsp : Xsp (Formalism.L2.SG.Saturated.mapL ψ⁻¹ (inv_mem hψ) y.1) = Xsp (lf D (X.Fu u')) := by
    rw [Xsp_mapL]
    have h2 := hfl D.R.rS
    have hXr : Xflag (lf D (X.Fu u')) D.R.rS = Xsp (lf D (X.Fu u')) := Xa_r' (X.Fu u')
    have hXr' : Xflag y.1 D.R.rS = Xsp y.1 := Xa_r' y.1.fl
    rw [hXr, hXr'] at h2
    rw [← h2, ← Submodule.map_comp]
    have : ((ψ⁻¹ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V) ∘ₗ
        (ψ : (VS D).V →ₗ[D.host.E] (VS D).V) = LinearMap.id := by
      ext v; show ψ.symm (ψ v) = v; simp
    rw [this, Submodule.map_id]
  have hXS : Formalism.HermitianLatticesTheory.gmap δ (XS D (X.Fu u')) = XS D (X.Fu u') :=
    calc Formalism.HermitianLatticesTheory.gmap δ (XS D (X.Fu u')) = XS D (Formalism.L2.SG.Saturated.mapFlag δ hδi (X.Fu u')) :=
          (XS_mapFlag D δ hδi _).symm
      _ = XS D F2 := congrArg (XS D) hF2eq
      _ = Formalism.HermitianLatticesTheory.gmap ψ⁻¹ (XS D y.1.fl) := XS_mapFlag D ψ⁻¹ (inv_mem hψ) y.1.fl
      _ = Formalism.HermitianLatticesTheory.gmap ψ⁻¹ (XLam s.lam y.1) := congrArg _ hXSy.symm
      _ = XLam (Formalism.HermitianLatticesTheory.gmap ψ⁻¹ s.lam) (Formalism.L2.SG.Saturated.mapL ψ⁻¹ (inv_mem hψ) y.1) :=
          (XLam_mapL ψ⁻¹ (inv_mem hψ) s.lam y.1).symm
      _ = XLam s.lam' (Formalism.L2.SG.Saturated.mapL ψ⁻¹ (inv_mem hψ) y.1) := by rw [hψΛ']
      _ = XLam s.lam' (lf D (X.Fu u')) := by unfold XLam; rw [hXsp]
      _ = XS D (X.Fu u') := hXΛ'
  have hXSΛ' : XS D (X.Fu u') ≤ s.lam' := by rw [← hXΛ']; exact inf_le_left
  have hδ1 : ∀ x ∈ latSpan (aaS D) (X.Fu u').e, δ x ∈ s.lam' := fun x hx => by
    rw [latSpan_aaS] at hx
    have : δ x ∈ Formalism.HermitianLatticesTheory.gmap δ (XS D (X.Fu u')) := (gmap_apply_mem δ _ x).2 hx
    rw [hXS] at this
    exact hXSΛ' this
  have hδ2 : ∀ x ∈ latSpan (aaS D) (X.Fu u').e, δ.symm x ∈ s.lam' := fun x hx => by
    rw [latSpan_aaS] at hx
    rw [← hXS, mem_gmap_iff] at hx
    exact hXSΛ' hx
  set μ := lequiv hee hff hef hδi hXδ with hμdef
  have hμ : μ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := lequiv_isom hee hff hef hδi hXδ
  have hμΛ : Formalism.HermitianLatticesTheory.gmap μ s.lam' = s.lam' :=
    gmap_lequiv hee hff hef hδi hXδ (aaS D) hsplit hLp hunΛ' hδ1 hδ2
  have hμz : μ (X.Fu u').z = (X.Fu u').z := lmap_perp _ (hLp _ hzL)
  have hμe : ∀ a, μ ((X.Fu u').e a) = δ ((X.Fu u').e a) := lequiv_e hee hff hef hδi hXδ
  have hμX : ∀ x ∈ Submodule.span D.host.E (Set.range (X.Fu u').e), μ x = δ x := fun x hx => by
    show lmap (X.Fu u').e f δ x = δ x
    rw [lmap_apply, pj_of_memX hee hef _ hx, pX_of_mem hef _ hx, pY_of_memX hee _ hx]; simp
  refine ⟨μ, hμ, hμΛ, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [hμX x hx]; exact hXδ x hx
  · have hx0 : ∀ a, (VS D).hT ((X.Fu u').e a) x = 0 := fun a =>
      (mem_orth' _ x).1 hx _ (Submodule.subset_span ⟨a, rfl⟩)
    have hY : pY (X.Fu u').e f x = 0 := by rw [pY_apply]; simp [hx0]
    have e1 : μ x = pj (X.Fu u').e f x + δ (pX (X.Fu u').e f x) := by
      show lmap (X.Fu u').e f δ x = _
      rw [lmap_apply, hY]; simp
    have e2 : x = pX (X.Fu u').e f x + pj (X.Fu u').e f x := by
      conv_lhs => rw [decomp (e := (X.Fu u').e) (f := f) x]
      rw [hY, add_zero]
    have e3 : μ x - x = δ (pX (X.Fu u').e f x) - pX (X.Fu u').e f x :=
      calc μ x - x = (pj (X.Fu u').e f x + δ (pX (X.Fu u').e f x)) -
            (pX (X.Fu u').e f x + pj (X.Fu u').e f x) := by rw [← e2, e1]
        _ = δ (pX (X.Fu u').e f x) - pX (X.Fu u').e f x := by abel
    rw [e3]
    exact Submodule.sub_mem _ (hXδ _ (pX_mem x)) (pX_mem x)
  · have hg : β * s.lin * μ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := by rw [← hψdef]; exact mul_mem hψ hμ
    have key : ∀ a, ψ (μ ((X.Fu u').fvec a)) = frame y.1 a := by
      intro a
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp only [FlagG.fvec, Fin.snoc_last]
        rw [hμz, hzψ]
      · simp only [FlagG.fvec, Fin.snoc_castSucc]
        rw [hμe, hδe', LinearEquiv.apply_symm_apply]
    have hz2 : ψ (μ (X.Fu u').z) = y.1.zt := by rw [hμz, hzψ, hyzt]
    subst hψdef
    refine ⟨1, one_mem_NLam _ _, 1, one_mem_NLam _ _, fun a => ?_, ?_⟩
    · exact (frame_mapLF hg (X.Fu u') a).trans (key a)
    · exact (zt_mapLF hg (X.Fu u')).trans hz2
end Formalism.L2.SG.Pf.Act
