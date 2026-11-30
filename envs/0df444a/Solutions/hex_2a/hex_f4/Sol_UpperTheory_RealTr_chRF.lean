-- Prove2me | solution 1 for UpperTheory.RealTr.chRF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:27:13.836554+00:00
-- url     : https://prove2.me/submissions/610d8fa6-3ab4-4972-a424-1fd295c6c416

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfBasic
import Definitions.hex_07.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SgSmul
import Definitions.hex_90.hex_19.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DominantRearrangementProperties
import Definitions.hex_e9.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SymOfMul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_6d.hex_95.Thm_UpperTheory_RealTr_cfBasic
import Theorems.hex_d6.hex_1a.Thm_UpperTheory_RealTr_denom
import Theorems.hex_cb.hex_8e.Thm_UpperTheory_RealTr_rearr
import Theorems.hex_7b.hex_d0.Thm_UpperTheory_RealTr_sig_coe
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
attribute [local simp] UpperTheory.RealTr.sig_coe


section
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
private theorem fr_ext {n : ℕ} (f g : FR n) (h : ∀ x, cf f x = cf g x) : f = g :=
  (UpperTheory.RealTr.cfBasic n).2.2.1 f g h
private theorem cf_add' {n : ℕ} (f g : FR n) (x : Wt n) : cf (f + g) x = cf f x + cf g x :=
  ((UpperTheory.RealTr.cfBasic n).2.2.2.1 f g 0 x).1
private theorem cf_smul' {n : ℕ} (c : ℂ) (f : FR n) (x : Wt n) : cf (c • f) x = c * cf f x :=
  ((UpperTheory.RealTr.cfBasic n).2.2.2.1 f f c x).2
private theorem cf_zero' {n : ℕ} (x : Wt n) : cf (0 : FR n) x = 0 := by
  have := cf_smul' (0 : ℂ) (0 : FR n) x
  simpa using this
private theorem cf_sum' {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → FR n) (x : Wt n) :
    cf (∑ i ∈ s, f i) x = ∑ i ∈ s, cf (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cf_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cf_add', ih]
private theorem cf_ex {n : ℕ} (y x : Wt n) : cf (ex y) x = if y = x then 1 else 0 := by
  classical
  simp [cf, ex, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
private theorem ex_sum {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → Wt n) :
    ∏ i ∈ s, ex (f i) = ex (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero']
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ex_add']
private theorem wtB_sum {n : ℕ} (B : Finset (Fin n × Fin n)) : wtB B = ∑ p ∈ B, rt p.1 p.2 := by
  funext c
  simp only [wtB, rt, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
  simp [Finset.sum_boole, eq_comm]
private theorem wtB_pos (n : ℕ) : wtB (posP n) = (2 : ℝ) • rhoV n := by
  funext c
  have h1 : ((posP n).filter fun p => p.1 = c).card = n - 1 - (c : ℕ) := by
    have : ((posP n).filter fun p => p.1 = c) = (Finset.Ioi c).image (fun b => (c, b)) := by
      ext ⟨a, b⟩
      simp [posP]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
      · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Fin.card_Ioi]
  have h2 : ((posP n).filter fun p => p.2 = c).card = (c : ℕ) := by
    have : ((posP n).filter fun p => p.2 = c) = (Finset.Iio c).image (fun a => (a, c)) := by
      ext ⟨a, b⟩
      simp [posP]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
      · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Fin.card_Iio]
  have hc : (c : ℕ) + 1 ≤ n := c.2
  have h3 : ((n - 1 - (c : ℕ) : ℕ) : ℝ) = (n : ℝ) - 1 - (c : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  simp only [wtB, h1, h2, h3, Pi.smul_apply, smul_eq_mul, rhoV]
  ring
private theorem chR_eq (n : ℕ) : chR n = ∑ B ∈ (posP n).powerset, ex (rhoV n - wtB B) := by
  rw [chR, Finset.prod_one_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [ex_sum, ← ex_add', wtB_sum, Finset.sum_neg_distrib, sub_eq_add_neg]
private theorem tw_ex {n : ℕ} (w : Equiv.Perm (Fin n)) (y : Wt n) : tw w (ex y) = ex (y ∘ w) := by
  simp [tw, ex, AddMonoidAlgebra.lift_single]
private theorem cf_tw {n : ℕ} (w : Equiv.Perm (Fin n)) (f : FR n) (x : Wt n) :
    cf (tw w f) (x ∘ w) = cf f x := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [cf_zero']
  | add f g hf hg => rw [map_add, cf_add', cf_add', hf, hg]
  | single a b =>
    have h : AddMonoidAlgebra.single a b = b • (ex a : FR n) := by simp [ex]
    rw [h, map_smul, cf_smul', cf_smul', tw_ex, cf_ex, cf_ex]
    simp [w.surjective.injective_comp_right.eq_iff]
private theorem sg_ne {n : ℕ} (w : Equiv.Perm (Fin n)) : sg w ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> simp [sg, h]
private theorem tw_asym {n : ℕ} (w : Equiv.Perm (Fin n)) (g : FR n) (hg : ASym g) :
    tw w g = sg w⁻¹ • g := by
  refine fr_ext _ _ fun x => ?_
  have h1 := cf_tw w g (x ∘ (w⁻¹ : Equiv.Perm (Fin n)))
  have h2 := hg w⁻¹ x
  have h3 : (x ∘ (w⁻¹ : Equiv.Perm (Fin n))) ∘ w = x := by funext a; simp
  rw [h3] at h1
  rw [h1, cf_smul', h2]
private theorem sym_of_mul {n : ℕ} (d e h : FR n) (hd : ASym d) (he : ASym e) (hd0 : d ≠ 0)
    (hm : e = d * h) : Sym h := by
  intro w x
  have h1 : tw w e = tw w d * tw w h := by rw [hm, map_mul]
  rw [tw_asym w e he, tw_asym w d hd, hm, smul_mul_assoc] at h1
  have h2 : d * h = d * tw w h := smul_right_injective _ (sg_ne w⁻¹) h1
  have h3 : h = tw w h := mul_left_cancel₀ hd0 h2
  conv_lhs => rw [h3]
  exact cf_tw w h x
private theorem alt_ne {n : ℕ} (x : Wt n) (hx : StrictAnti x) : alt x ≠ 0 := by
  intro h
  have := ((UpperTheory.RealTr.cfBasic n).2.2.2.2.2.2.2.2.2.2.2.1 x hx).1
  rw [h, cf_zero'] at this
  exact zero_ne_one this
private theorem denom_mul (n : ℕ) : alt ((2 : ℝ) • rhoV n) = alt (rhoV n) * chR n := by
  have h2 := UpperTheory.RealTr.denom n 2
  have h1 := UpperTheory.RealTr.denom n 1
  simp only [one_smul] at h1
  rw [h2, h1, chR]
  have e : ex ((2 : ℝ) • rhoV n) = ex (rhoV n) * ex (rhoV n) := by
    rw [← ex_add', two_smul]
  have f : ∀ p ∈ posP n, (1 - ex (-((2 : ℝ) • rt p.1 p.2)) : FR n) =
      (1 - ex (-rt p.1 p.2)) * (1 + ex (-rt p.1 p.2)) := by
    intro p _
    have : ex (-((2 : ℝ) • rt p.1 p.2)) = ex (-rt p.1 p.2) * ex (-rt p.1 p.2) := by
      rw [← ex_add', two_smul, neg_add]
    rw [this]; ring
  rw [Finset.prod_congr rfl f, Finset.prod_mul_distrib, e]
  ring
private theorem even_chR (n : ℕ) (x : Wt n) : cf (chR n) (-x) = cf (chR n) x := by
  classical
  rw [chR_eq, cf_sum', cf_sum']
  refine Finset.sum_nbij' (fun B => posP n \ B) (fun B => posP n \ B) ?_ ?_ ?_ ?_ ?_
  · intro B _; simp
  · intro B _; simp
  · intro B hB; simpa using Finset.inter_eq_right.2 (Finset.mem_powerset.1 hB)
  · intro B hB; simpa using Finset.inter_eq_right.2 (Finset.mem_powerset.1 hB)
  · intro B hB
    have hs : wtB (posP n \ B) + wtB B = (2 : ℝ) • rhoV n := by
      rw [← wtB_pos, wtB_sum, wtB_sum, wtB_sum]
      exact Finset.sum_sdiff (Finset.mem_powerset.1 hB)
    have hy : rhoV n - wtB (posP n \ B) = -(rhoV n - wtB B) := by
      have : wtB (posP n \ B) = (2 : ℝ) • rhoV n - wtB B := eq_sub_of_add_eq hs
      rw [this, two_smul]; abel
    have hi : (rhoV n - wtB B = -x) ↔ (-(rhoV n - wtB B) = x) :=
      ⟨fun e => by rw [e, neg_neg], fun e => by rw [← e, neg_neg]⟩
    rw [hy, cf_ex, cf_ex]
    simp only [hi]
private theorem supp_chR (n : ℕ) (x : Wt n) (h : cf (chR n) x ≠ 0) :
    ∃ B ⊆ posP n, x = rhoV n - wtB B := by
  rw [chR_eq, cf_sum'] at h
  obtain ⟨B, hB, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨B, Finset.mem_powerset.1 hB, ?_⟩
  rw [cf_ex] at hne
  by_contra hc
  exact hne (if_neg fun e => hc e.symm)
private theorem rt_self {n : ℕ} (a : Fin n) : rt a a = 0 := by simp [rt]
private theorem rt_swap {n : ℕ} (a b : Fin n) : rt b a = -rt a b := by simp [rt]
private theorem prod_all (n : ℕ) :
    ∏ a, ∏ b, (1 + ex (rt a b)) = (2 : ℂ) ^ n • (chR n * chR n) := by
  classical
  set g : Fin n × Fin n → FR n := fun p => 1 + ex (rt p.1 p.2) with hg
  have h0 : ∏ a, ∏ b, (1 + ex (rt a b)) = ∏ p : Fin n × Fin n, g p := by
    rw [Fintype.prod_prod_type]
  have hsplit : ∏ p : Fin n × Fin n, g p =
      (∏ p ∈ posP n, g p) * ((∏ a : Fin n, g (a, a)) * ∏ p ∈ posP n, g (p.2, p.1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2) g]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 < p.2) (fun p => p.1 = p.2) g]
    congr 1
    · refine Finset.prod_nbij' (fun p => p.1) (fun a => (a, a)) ?_ ?_ ?_ ?_ ?_
      · intro p _; simp
      · intro a _; simp
      · rintro ⟨a, b⟩ h
        simp at h
        simp [h.2]
      · intro a _; rfl
      · rintro ⟨a, b⟩ h
        simp at h
        simp [h.2]
    · refine Finset.prod_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ h
        simp at h
        simp only [posP, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_ne h.1 (Ne.symm h.2)
      · rintro ⟨a, b⟩ h
        simp only [posP, Finset.mem_filter, Finset.mem_univ, true_and] at h
        simp [h.le, h.ne']
      · intro p _; rfl
      · intro p _; rfl
      · intro p _; rfl
  have hd : ∏ a : Fin n, g (a, a) = (2 : FR n) ^ n := by
    simp [hg, rt_self, ex_zero', one_add_one_eq_two]
  have hs : ∀ p ∈ posP n, g (p.2, p.1) = 1 + ex (-rt p.1 p.2) := by
    intro p _
    simp only [hg]
    rw [rt_swap p.1 p.2]
  have hq : ∏ p ∈ posP n, g p = ex ((2 : ℝ) • rhoV n) * ∏ p ∈ posP n, (1 + ex (-rt p.1 p.2)) := by
    have : ∀ p ∈ posP n, g p = ex (rt p.1 p.2) * (1 + ex (-rt p.1 p.2)) := by
      intro p _
      rw [mul_add, mul_one, ← ex_add', add_neg_cancel, ex_zero', add_comm]
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, ex_sum, ← wtB_sum, wtB_pos]
  have e2 : ex ((2 : ℝ) • rhoV n) = ex (rhoV n) * ex (rhoV n) := by rw [← ex_add', two_smul]
  rw [h0, hsplit, hd, Finset.prod_congr rfl hs, hq, e2, Algebra.smul_def, chR]
  simp only [map_pow, map_ofNat]
  ring
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
namespace UpperTheory.RealTr
theorem _root_.solution :
    ∀ n : ℕ, alt ((2 : ℝ) • rhoV n) = alt (rhoV n) * chR n ∧ alt (rhoV n) ≠ 0 ∧ chR n ≠ 0 ∧ Sym (chR n) ∧ (∀ x, cf (chR n) (-x) = cf (chR n) x) ∧
      (∀ x, cf (chR n) x ≠ 0 → ∃ B ⊆ posP n, x = rhoV n - wtB B) ∧
      ∏ a, ∏ b, (1 + ex (rt a b)) = (2 : ℂ) ^ n • (chR n * chR n) ∧ wtB (posP n) = (2 : ℝ) • rhoV n ∧
      ∀ B : Finset (Fin n × Fin n), wtB B = ∑ p ∈ B, rt p.1 p.2 := by
  intro n
  have hρ : StrictAnti (rhoV n) := (UpperTheory.RealTr.rearr n).2.2.1
  have h2ρ : StrictAnti ((2 : ℝ) • rhoV n) := fun a b h => by
    have := hρ h
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hA := (UpperTheory.RealTr.cfBasic n).2.2.2.2.2.2.2.2.1
  have hm := denom_mul n
  have hd := alt_ne _ hρ
  refine ⟨hm, hd, ?_, sym_of_mul _ _ _ (hA _) (hA _) hd hm, even_chR n, supp_chR n, prod_all n, wtB_pos n, wtB_sum⟩
  intro h0
  rw [h0, mul_zero] at hm
  exact alt_ne _ h2ρ hm
end UpperTheory.RealTr
