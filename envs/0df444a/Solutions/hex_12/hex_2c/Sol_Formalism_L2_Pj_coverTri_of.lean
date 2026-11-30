-- Prove2me | solution 1 for Formalism.L2.Pj.coverTri_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:32:51.616472+00:00
-- url     : https://prove2.me/submissions/def92ea8-e1e3-495a-972e-657d9de5162b

import Definitions.hex_df.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifLeaves
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Theorems.hex_f7.hex_33.Thm_Formalism_L2_Pj_sum_eb_apply
import Theorems.hex_1a.hex_72.Thm_Formalism_L2_Pj_sum_single_eb
import Theorems.hex_8c.hex_32.Thm_Formalism_L2_Pj_blkE_apply
import Theorems.hex_49.hex_ab.Thm_Formalism_L2_Pj_blkL_col
import Theorems.hex_67.hex_ce.Thm_Formalism_L2_Pj_isDerivAt0_comp
import Theorems.hex_5f.hex_a2.Thm_Formalism_L2_Pj_isCombAt_zero
import Theorems.hex_0f.hex_4b.Thm_Formalism_L2_Pj_isCombAt_empty
import Theorems.hex_bb.hex_2b.Thm_Formalism_L2_Pj_derivAt_exists
import Theorems.hex_e5.hex_fe.Thm_Formalism_L2_Pj_derivAt_unique
import Theorems.hex_03.hex_e5.Thm_Formalism_L2_Pj_derivAt_of_comb
import Theorems.hex_c0.hex_d3.Thm_Formalism_L2_Pj_isPeriod_blk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_79.hex_27.Thm_Formalism_L2_Pj_isCombAt_exists
import Theorems.hex_d7.hex_62.Thm_Formalism_L2_Pj_isCombAt_single
import Theorems.hex_3c.hex_9b.Thm_Formalism_L2_Pj_isCombAt_unique
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace Formalism.L2.Pj
theorem _root_.solution {g : ℕ} (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ))
    (F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1))
    (M : ModelsOf F r) (hMB : ModelBase M) (hR : IsTypeFn H Dw.p Dw.q (fun j => relab c σ (e j).1))
    (hT : TanLin Xo) (hU : ExpUniq e F) (hL : ExpLin e F) (hTE : ExpTan e F) (hOX : PerOntoX e F M) :
    CoverTri e F M := by
  intro y
  obtain ⟨k, P0, hP0, hu0⟩ := F.onto y.x y.x_over
  choose D1 hD1 using fun (τ : E →+* ℂ) (i : Fin (Dw.mult τ)) => derivAt_exists hP0 (eb e τ i)
  have htan : ∀ τ i, IsTanAt y.x (D1 τ i) := fun τ i => by
    have := (hTE k _ hP0 _ _ (hD1 τ i)).1
    rw [hu0] at this
    exact this
  have heig : ∀ τ i, IsEigAt c τ (D1 τ i) := fun τ i => by
    have := (hTE k _ hP0 _ _ (hD1 τ i)).2 (e.symm ⟨τ, i⟩) rfl
    rw [Equiv.apply_symm_apply] at this
    exact this
  have hbas : ∀ τ (i : Fin (Dw.mult τ)), ∃ a : Fin (Dw.mult τ) → CAt σ, IsCombAt y.x (y.u τ) a (D1 τ i) :=
    fun τ i => (y.basis τ _ (htan τ i) (heig τ i)).exists
  choose Acol hAcol using hbas
  let A : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ := fun τ => Matrix.of fun i l => Acol τ l i
  have hAc : ∀ τ l, IsCombAt y.x (y.u τ) (fun j => A τ j l) (D1 τ l) := fun τ l => hAcol τ l
  have hzero : ∀ τ (cv : Fin (Dw.mult τ) → ℂ), (A τ).mulVec cv = 0 → cv = 0 := by
    intro τ cv hcv
    obtain ⟨w0, hw0⟩ := derivAt_exists hP0 (∑ l, cv l • eb e τ l)
    have h1 : IsCombAt (F.u k P0) (D1 τ) cv w0 := hL k _ hP0 _ _ _ cv w0 (hD1 τ) hw0
    rw [hu0] at h1
    have h2 : IsCombAt y.x (y.u τ) ((A τ).mulVec cv) w0 :=
      hT (CAt σ) y.x (y.u τ) (y.tan τ) (D1 τ) (A τ) cv w0 (hAc τ) h1
    rw [hcv] at h2
    have hw1 := isCombAt_zero (y.tan τ) h2
    obtain ⟨w00, hw00⟩ := derivAt_exists hP0 0
    have h3 : IsCombAt (F.u k P0) (Fin.elim0 : Fin 0 → (Sp (DualNumber (CAt σ)) ⟶ Xo.univ.t.G.left))
        (Fin.elim0 : Fin 0 → ℂ) w00 :=
      hL k _ hP0 0 Fin.elim0 Fin.elim0 Fin.elim0 w00 (fun j => j.elim0) (by simpa using hw00)
    rw [hu0] at h3
    have hw2 := isCombAt_empty h3
    have hw12 : w0 = w00 := hw1.trans hw2.symm
    have h4 : IsDerivAt0 (fun z => (F.ex k P0 z).left) 0 w0 := by
      rw [hw12]
      exact hw00
    have h5 := derivAt_unique hTE hP0 hw0 h4
    funext l
    have := congrFun h5 (e.symm ⟨τ, l⟩)
    rw [sum_eb_apply] at this
    simpa using this
  have hunit : ∀ τ, IsUnit (A τ).det := fun τ => by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro c1 c2 h12
    have := hzero τ (c1 - c2) (by rw [Matrix.mulVec_sub, h12, sub_self])
    exact sub_eq_zero.1 this
  have hAB : ∀ τ, A τ * (A τ)⁻¹ = 1 := fun τ => Matrix.mul_nonsing_inv _ (hunit τ)
  have hyD : ∀ τ (i : Fin (Dw.mult τ)),
      IsDerivAt0 (fun z => (F.ex k P0 z).left) (∑ l, (A τ)⁻¹ l i • eb e τ l) (y.u τ i) := by
    intro τ i
    obtain ⟨w', hw'⟩ := isCombAt_exists (htan τ) (fun l => (A τ)⁻¹ l i)
    have h2 : IsCombAt y.x (y.u τ) ((A τ).mulVec fun l => (A τ)⁻¹ l i) w' :=
      hT (CAt σ) y.x (y.u τ) (y.tan τ) (D1 τ) (A τ) _ w' (hAc τ) hw'
    have hcol : ((A τ).mulVec fun l => (A τ)⁻¹ l i) = (Pi.single i (1 : ℂ) : Fin (Dw.mult τ) → ℂ) := by
      funext j
      have := congrFun (congrFun (hAB τ) j) i
      rw [Matrix.mul_apply] at this
      show ∑ l, A τ j l * (A τ)⁻¹ l i = (Pi.single i (1 : ℂ) : Fin (Dw.mult τ) → ℂ) j
      rw [this, Matrix.one_apply, Pi.single_apply]
    rw [hcol] at h2
    have h3 : w' = y.u τ i := isCombAt_unique h2 (isCombAt_single (y.tan τ) i)
    rw [← h3]
    have hw'' : IsCombAt (F.u k P0) (D1 τ) (fun l => (A τ)⁻¹ l i) w' := by
      rw [hu0]
      exact hw'
    exact derivAt_of_comb hL hP0 (hD1 τ) hw''
  have hP2 := isPeriod_blk P0 A hunit hP0
  have hrel : ∀ a, blkP (e := e) A hunit P0 (LinearEquiv.refl (𝓞 E) (F.Di k).La a) =
      blkE e A hunit (P0 a) := fun a => rfl
  have hx2 : F.u k (blkP (e := e) A hunit P0) = F.u k P0 :=
    ((F.fibre k _ _ hP0 hP2).2 ⟨LinearEquiv.refl _ _, blkE e A hunit, fun a b => rfl, fun a _ => ⟨0, by simp⟩,
      fun a => ⟨0, by simp⟩, hrel⟩).symm
  have hex := hU k _ _ hP0 hP2 (LinearEquiv.refl _ _) (blkE e A hunit) (fun a b => rfl) (fun a _ => ⟨0, by simp⟩)
    (fun a => ⟨0, by simp⟩) hrel
  obtain ⟨x', hx', hxe⟩ := hOX hMB hR k _ hP2
  refine ⟨k, ⟨x', hx'⟩, blkP (e := e) A hunit P0, fun a j => by rw [← hxe]; rfl, hx2.trans hu0,
    fun v hv τ i => ?_⟩
  have hd : IsDerivAt0 (fun z => (F.ex k (blkP (e := e) A hunit P0) z).left) (eb e τ i) (y.u τ i) := by
    have := isDerivAt0_comp (e1 := fun z => (F.ex k P0 z).left)
      (e2 := fun z => (F.ex k (blkP (e := e) A hunit P0) z).left) (blkE e A hunit) hex (hyD τ i)
    rw [blkE_apply, blkL_col e A τ _ (hAB τ) i] at this
    exact this
  have hd' : IsDerivAt0 (fun z => (F.ex k (blkP (e := e) A hunit P0) z).left)
      (∑ j, (Pi.single i (1 : ℂ) : Fin (Dw.mult τ) → ℂ) j • eb e τ j) (y.u τ i) := by
    rw [sum_single_eb]
    exact hd
  have hc := hL k _ hP2 _ (eb e τ) (v τ) _ (y.u τ i) (hv τ) hd'
  rw [hx2.trans hu0] at hc
  exact ⟨Pi.single i 1, by simp, fun j hj => Pi.single_eq_of_ne (ne_of_lt hj).symm _, hc⟩
end Formalism.L2.Pj
