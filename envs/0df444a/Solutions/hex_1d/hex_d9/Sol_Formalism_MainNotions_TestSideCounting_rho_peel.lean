-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.rho_peel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:58:23.039566+00:00
-- url     : https://prove2.me/submissions/f70b0f75-679b-4898-9970-c578191d1602

import Definitions.hex_f9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DualWeylZeroConst
import Definitions.hex_44.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_VFlatSupported
import Theorems.hex_4c.hex_66.Thm_Formalism_MainNotions_TestSideCounting_V_flat_supported
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_39.hex_03.Thm_Formalism_GradedWeylDivisibility_one_mem_dualWeyl
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_83.hex_54.Thm_Formalism_L2_G_Model_bePerfect
import Theorems.hex_44.hex_8f.Thm_Formalism_L2_G_Model_dualInclusionLattices
import Theorems.hex_46.hex_57.Thm_Formalism_L2_G_Model_edgeLat
import Theorems.hex_30.hex_ea.Thm_Formalism_L2_G_Model_p_eq
import Theorems.hex_0d.hex_86.Thm_Formalism_L2_G_Model_products_sections_integral
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det
import Theorems.hex_bb.hex_d6.Thm_Formalism_MainNotions_Pf14_Ar_add
import Theorems.hex_ec.hex_7c.Thm_Formalism_MainNotions_Pf14_be_smulK_right
import Theorems.hex_2b.hex_f2.Thm_Formalism_MainNotions_Pf14_edge_lattice_adapted_basis
import Theorems.hex_3c.hex_51.Thm_Formalism_MainNotions_Pf14_edge_lattice_mul_of_weight_sum
import Theorems.hex_de.hex_c5.Thm_Formalism_MainNotions_Pf14_mem_scale
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_b5.hex_6f.Thm_Formalism_MainNotions_Pf14_w_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_d1.Thm_Formalism_MainNotions_TestSideCounting_anti_zero
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_TestSideCounting_blockEmb_supported
import Theorems.hex_54.hex_4d.Thm_Formalism_MainNotions_TestSideCounting_extD_spec
import Theorems.hex_27.hex_b0.Thm_Formalism_MainNotions_TestSideCounting_lamAt_congr
import Theorems.hex_82.hex_b5.Thm_Formalism_MainNotions_TestSideCounting_lamAt_zero
import Theorems.hex_e9.hex_1d.Thm_Formalism_MainNotions_TestSideCounting_nuOf_zero
import Theorems.hex_1d.hex_fb.Thm_Formalism_MainNotions_TestSideCounting_p_zpow
import Theorems.hex_16.hex_57.Thm_Formalism_MainNotions_TestSideCounting_peelMap_coe
import Theorems.hex_29.hex_1d.Thm_Formalism_MainNotions_TestSideCounting_peel_HL
import Theorems.hex_11.hex_09.Thm_Formalism_MainNotions_TestSideCounting_peel_Re
import Theorems.hex_f6.hex_51.Thm_Formalism_MainNotions_TestSideCounting_prod_split
import Theorems.hex_d1.hex_86.Thm_Formalism_MainNotions_TestSideCounting_slice_mul
import Theorems.hex_f0.hex_fd.Thm_Formalism_MainNotions_TestSideCounting_slice_mul_left
import Theorems.hex_04.hex_7a.Thm_P2M_Formalism_MainNotions_TestSideCounting_Re__le_scale_91310ed26362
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (lb_D lb_D_det)
set_option maxHeartbeats 1600000
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (h : HidaSetting p n' W Qq O Kf ι σ j w) {m : ℕ} (r : ℕ)
    (TT : Finset (Fin n')) (d : Fin n' → ℕ) (hd0 : ∀ s, s ∉ TT → d s = 0)
    (rest lam restT lamT sp : Fin n' → Fin (m + 1) → ℤ) (hPl : Peel TT lam lamT sp) (hPr : Peel TT rest restT sp)
    (hdlT : IsDominant lamT) (hdsp : IsDominant sp) (hlam : lam = lamT + sp)
    (hrest : rest = restT + sp) (c0 lossT κ M : ℕ) (hM : ordMax r sp ≤ M) (e : Edge W Qq (m + 1))
    (he : IsEdge p n' r e) (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d)))
    (hT : RhoAtG p n' ι σ w r TT d restT lamT c0 lossT κ e Θ) :
    RhoAtG p n' ι σ w r TT d rest lam c0 (lossT + M) κ e Θ := by
  classical
  obtain ⟨IxT, ρT, L1, L2, L3, Op, Nd⟩ := hT
  have hw := w_ne_zero h
  have hp0 : (p : Kf) ≠ 0 := by rw [Formalism.L2.G.Model.p_eq h]; exact pow_ne_zero _ hw
  set cw : Kf := algebraMap O Kf w with hcw
  set cp : Kf := (p : Kf) ^ Ar r sp with hcp
  have bp := fun e' (he' : IsEdge p n' r e') => Formalism.L2.G.Model.bePerfect p n' W Qq O Kf ι σ j w h m r sp hdsp e' he'
  have G1 : ∀ G ∈ Re' p ι σ w r sp e, ∀ Q ∈ Re p ι σ w r sp e,
      ∃ a : O, be p r sp Q G = cw ^ (0 : ℤ) * algebraMap O Kf a := by
    intro G hG Q hQ
    obtain ⟨a, ha⟩ := ((bp e he).1 G).1 hG Q hQ
    exact ⟨a, by rw [zpow_zero, one_mul, ha]⟩
  have G0 : ∀ G ∈ Re' p ι σ w r sp e, ∃ G' ∈ dualLat O Kf (HL (O := O) ι σ sp e.tgt), cw ^ (-(M : ℤ)) • G' = G :=
    fun G hG => mem_scale.1 (Re'_le_scale h m r sp hdsp e he M hM hG)
  have G2 : ∀ G ∈ Re' p ι σ w r sp e, ∀ e' : Edge W Qq (m + 1), IsEdge p n' r e' → e'.tgt = e.tgt →
      ∀ Q ∈ Re p ι σ w r sp e', ∃ a : O, be p r sp Q G = cw ^ (-(M : ℤ)) * algebraMap O Kf a := by
    intro G hG e' he' htg Q hQ
    obtain ⟨G', hG', rfl⟩ := G0 G hG
    have h1 : G' ∈ Re' p ι σ w r sp e' :=
      (Formalism.L2.G.Model.dualInclusionLattices p n' W Qq O Kf ι σ j w h m r sp hdsp e' he').2 (by rw [htg]; exact hG')
    obtain ⟨a, ha⟩ := ((bp e' he').1 G').1 h1 Q hQ
    exact ⟨a, by rw [be_smulK_right, ha]⟩
  have G3 : ∀ G ∈ Re' p ι σ w r sp e, ∀ Q ∈ HL (O := O) ι σ sp e.tgt,
      ∃ a : O, G Q = cw ^ (-(M : ℤ)) * algebraMap O Kf a := by
    intro G hG Q hQ
    obtain ⟨G', hG', rfl⟩ := G0 G hG
    obtain ⟨a, ha⟩ := hG' Q hQ
    exact ⟨a, by rw [LinearMap.smul_apply, smul_eq_mul, ha]⟩
  have hmem0 : ∀ G ∈ Re' p ι σ w r sp e, ∀ u ∈ Re p ι σ w r lam e, peelMap hPl cp G u ∈ Re p ι σ w r lamT e := by
    intro G hG u hu
    obtain ⟨z, hz, hze⟩ := mem_scale.1 (peel_Re h hPl hlam hdlT hdsp r e he 0 G (G1 G hG) u hu)
    rw [zpow_zero, one_smul] at hze
    rw [← hze]
    exact hz
  refine ⟨IxT × {G : Module.Dual Kf (Vsp Kf sp) // G ∈ Re' p ι σ w r sp e},
    fun x => (ρT x.1).comp (peelMap hPl cp x.2.1), ?_, ?_, ?_, ?_, ?_⟩
  · intro β u hu
    exact L1 β.1 _ (hmem0 _ β.2.2 u hu)
  · intro β e' he' htg u hu
    obtain ⟨z, hz, hze⟩ := mem_scale.1 (peel_Re h hPl hlam hdlT hdsp r e' he' (-(M : ℤ)) β.2.1
      (G2 _ β.2.2 e' he' htg) u hu)
    obtain ⟨z2, hz2, hz2e⟩ := mem_scale.1 (L2 β.1 e' he' htg z hz)
    refine mem_scale.2 ⟨z2, hz2, ?_⟩
    rw [LinearMap.comp_apply, ← hze, map_smul, ← hz2e, smul_smul, ← zpow_add₀ hw]
    congr 2
    push_cast
    ring
  · intro β u hu
    obtain ⟨gs, hgs, _, _, h3⟩ := Formalism.L2.G.Model.edgeLat h m r e he
    have hL : ∀ s : Fin n', ∃ g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf, IsUnit g.det ∧
        extO O ι σ s.val e.tgt = colSpan O g := fun s =>
      ⟨_, by
        rw [Matrix.det_mul, Matrix.det_mul]
        exact ((hgs _).mul (lb_D_det _ _ _ hw)).mul (lb_D_det _ _ _ hw), h3 s.val⟩
    obtain ⟨z, hz, hze⟩ := mem_scale.1 (peel_HL hPl hdlT hdsp e.tgt hL cp (cw ^ (-(M : ℤ))) β.2.1 (G3 _ β.2.2) u hu)
    obtain ⟨z2, hz2, hz2e⟩ := mem_scale.1 (L3 β.1 z hz)
    refine mem_scale.2 ⟨z2, hz2, ?_⟩
    rw [LinearMap.comp_apply, ← hze, map_smul, ← hz2e, smul_smul]
    congr 1
    have hAr : Ar r rest = Ar r restT + Ar r sp := by rw [hrest]; exact Ar_add r _ _
    rw [hAr, zpow_add₀ hp0, hcp]
    have : cw ^ (-((lossT + M : ℕ) : ℤ)) = cw ^ (-(M : ℤ)) * cw ^ (-(lossT : ℤ)) := by
      rw [← zpow_add₀ hw]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  · intro β F s u hu
    refine Op β.1 F (peelMap hPr cp β.2.1 s) (peelMap hPl cp β.2.1 u) ?_
    rw [peelMap_coe, peelMap_coe, hu, slice_mul_left TT _ _ _ (V_flat_supported TT d hd0 _ (Θ F).2), mul_smul_comm]
  · intro u hu hall
    have hz : ∀ G (hG : G ∈ Re' p ι σ w r sp e), peelMap hPl cp G u ∈ scale (cw ^ (1 : ℤ)) (Re p ι σ w r lamT e) :=
      fun G hG => Nd _ (hmem0 G hG u hu) (fun βT => hall (βT, ⟨G, hG⟩))
    obtain ⟨I, hI, x, π, _, _, _, _, _, c6, c7⟩ := edge_lattice_adapted_basis h m r sp hdsp e he
    cases nonempty_fintype I
    let spv : I → Vsp Kf sp := fun i => (cw ^ (-order r sp (π i))) • x i
    let Gv : I → Module.Dual Kf (Vsp Kf sp) := fun i => (cw ^ (-order r sp (π i)) * (p : Kf) ^ (-π i)) • x.coord i
    have hspv : ∀ i, spv i ∈ Re p ι σ w r sp e := fun i => by rw [← c6]; exact Submodule.subset_span ⟨i, rfl⟩
    have hGv : ∀ i, Gv i ∈ Re' p ι σ w r sp e := fun i => by rw [← c7]; exact Submodule.subset_span ⟨i, rfl⟩
    have hexp : ∀ y ∈ Vsp Kf lam, y = ∑ i, (cp • slice TT (extD (Gv i)) y) * ((spv i : Vsp Kf sp) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) := by
      intro y hy
      unfold Vsp tensorLat at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨F, hF, rfl⟩ := hy
        have hQ : ∏ s, blockEmb Kf s (if s ∈ TT then 1 else F s) ∈ Vsp Kf sp := by
          refine Submodule.subset_span ⟨_, fun s => ?_, rfl⟩
          by_cases hs : s ∈ TT
          · simp only [if_pos hs, lamAt_zero (hPl.top s hs).2, if_pos (anti_zero m), nuOf_zero]
            exact one_mem_dualWeyl
          · have := hF s
            simp only [if_neg hs, lamAt_congr (hPl.off s hs).2]
            exact this
        have hPs : ∏ s, blockEmb Kf s (if s ∈ TT then F s else 1) ∈
            supported Kf {v : Fin n' × (Fin (m + 1) × Fin (m + 1)) | v.1 ∈ TT} := by
          refine Subalgebra.prod_mem _ fun s _ => ?_
          by_cases hs : s ∈ TT
          · rw [if_pos hs]; exact blockEmb_supported s _ (fun s => s ∈ TT) hs
          · rw [if_neg hs, map_one]; exact Subalgebra.one_mem _
        have hQs : ∏ s, blockEmb Kf s (if s ∈ TT then 1 else F s) ∈
            supported Kf {v : Fin n' × (Fin (m + 1) × Fin (m + 1)) | v.1 ∉ TT} := by
          refine Subalgebra.prod_mem _ fun s _ => ?_
          by_cases hs : s ∈ TT
          · rw [if_pos hs, map_one]; exact Subalgebra.one_mem _
          · rw [if_neg hs]; exact blockEmb_supported s _ (fun s => s ∉ TT) hs
        have e1 : (⟨_, hQ⟩ : Vsp Kf sp) = ∑ i, (cp * Gv i ⟨_, hQ⟩) • spv i := by
          conv_lhs => rw [← x.sum_repr ⟨_, hQ⟩]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Gv, spv, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, smul_smul]
          congr 1
          have e3 : cp * (cw ^ (-order r sp (π i)) * (p : Kf) ^ (-π i)) * cw ^ (-order r sp (π i)) = 1 := by
            rw [hcp, p_zpow h, p_zpow h, ← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw]
            unfold order
            have : 2 * Ar r sp + (-(Ar r sp - π i) + 2 * -π i) + -(Ar r sp - π i) = 0 := by ring
            rw [this, zpow_zero]
          calc (x.repr ⟨_, hQ⟩) i = (cp * (cw ^ (-order r sp (π i)) * (p : Kf) ^ (-π i)) * cw ^ (-order r sp (π i))) *
                (x.repr ⟨_, hQ⟩) i := by rw [e3, one_mul]
            _ = _ := by ring
        have e2 := congrArg (fun t : Vsp Kf sp => (t : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)) e1
        simp only [Submodule.coe_sum, Submodule.coe_smul] at e2
        rw [prod_split TT F]
        have e4 : ∀ i, slice TT (extD (Gv i)) ((∏ s, blockEmb Kf s (if s ∈ TT then F s else 1)) *
            ∏ s, blockEmb Kf s (if s ∈ TT then 1 else F s)) =
            Gv i ⟨_, hQ⟩ • ∏ s, blockEmb Kf s (if s ∈ TT then F s else 1) := by
          intro i
          rw [slice_mul TT _ _ _ hPs hQs]
          congr 1
          exact extD_spec (Gv i) ⟨_, hQ⟩
        simp only [e4]
        conv_lhs => rw [e2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, smul_mul_assoc, mul_smul_comm]
      | zero => simp
      | add a b _ _ ha hb =>
        simp only [map_add, smul_add, add_mul, Finset.sum_add_distrib]
        rw [← ha, ← hb]
      | smul t a _ ha =>
        conv_lhs => rw [ha]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_comm cp t]
        simp only [smul_mul_assoc]
    choose z hzR hze using fun i => mem_scale.1 (hz (Gv i) (hGv i))
    refine mem_scale.2 ⟨∑ i, mulV hlam hdlT hdsp (z i) (spv i), Submodule.sum_mem _ fun i _ =>
      edge_lattice_mul_of_weight_sum D (Formalism.L2.G.Model.products_sections_integral D) p ι σ w hw r hlam hdlT hdsp e (mulV_coe hlam hdlT hdsp _ _) (hzR i)
        (hspv i), ?_⟩
    apply Subtype.ext
    rw [hexp u u.2]
    simp only [Submodule.coe_smul, Submodule.coe_sum, mulV_coe, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 := congrArg (fun t : Vsp Kf lamT => (t : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)) (hze i)
    simp only [Submodule.coe_smul, peelMap_coe] at h5
    rw [← h5, smul_mul_assoc]
end Formalism.MainNotions.TestSideCounting
