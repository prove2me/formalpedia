-- Prove2me | solution 1 for UpperTheory.V.Ws.sxMonoZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:01:18.734035+00:00
-- url     : https://prove2.me/submissions/7181e24d-2c12-4321-991e-1c7407aafc82

import Definitions.hex_2e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicContMap
import Definitions.hex_47.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_GdotSelf
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_28.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_MonoZero
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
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
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_54.hex_33.Thm_UpperTheory_V_GradeZeroInterpolatingElement_grp
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_b4.hex_b5.Thm_UpperTheory_V_Ws_sxGma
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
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
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
private theorem UpperTheory.V.Ws.single_diag_mem_of_inverse_differences_mem {A : Type} [CommRing A] (E : Subring A)
    (S : Subalgebra E (M4 A)) (d : Fin 4 → A) (hd : Matrix.diagonal d ∈ S) (hE : ∀ i, d i ∈ E)
    (i j1 j2 j3 : Fin 4) (hc : ∀ k, k = i ∨ k = j1 ∨ k = j2 ∨ k = j3)
    (n1 : j1 ≠ i) (n2 : j2 ≠ i) (n3 : j3 ≠ i) (u1 u2 u3 : A) (m1 : u1 ∈ E) (m2 : u2 ∈ E) (m3 : u3 ∈ E)
    (e1 : u1 * (d i - d j1) = 1) (e2 : u2 * (d i - d j2) = 1) (e3 : u3 * (d i - d j3) = 1) :
    Matrix.single i i (1 : A) ∈ S := by
  have hF : ∀ a b : A, a ∈ E → b ∈ E → (Matrix.diagonal (fun k => a * (d k - b)) : M4 A) ∈ S := by
    intro a b ha hb
    have h : (Matrix.diagonal (fun k => a * (d k - b)) : M4 A) =
        (⟨a, ha⟩ : E) • (Matrix.diagonal d - algebraMap E (M4 A) ⟨b, hb⟩) := by
      ext k l
      by_cases hkl : k = l
      · subst hkl
        simp [Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Subring.smul_def, mul_sub]
      · simp [Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, hkl, Subring.smul_def]
    rw [h]
    exact S.smul_mem (S.sub_mem hd (S.algebraMap_mem _)) _
  have hP := S.mul_mem (S.mul_mem (hF u1 (d j1) m1 (hE j1)) (hF u2 (d j2) m2 (hE j2)))
    (hF u3 (d j3) m3 (hE j3))
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal] at hP
  convert hP using 1
  ext k l
  by_cases hkl : k = l
  · subst hkl
    by_cases hki : k = i
    · subst hki
      simp [Matrix.single_apply, e1, e2, e3]
    · rcases hc k with h | h | h | h
      · exact absurd h hki
      · subst h; simp [Matrix.single_apply, Ne.symm n1]
      · subst h; simp [Matrix.single_apply, Ne.symm n2]
      · subst h; simp [Matrix.single_apply, Ne.symm n3]
  · simp [Matrix.single_apply, Matrix.diagonal_apply, hkl]
    rintro rfl rfl
    exact absurd rfl hkl
private theorem UpperTheory.V.Ws.single_mem_of_diag {A : Type} [CommRing A] (E : Subring A) (S : Subalgebra E (M4 A)) (d : Fin 4 → A)
    (hd : Matrix.diagonal d ∈ S) (hE : ∀ i, d i ∈ E) (hu : ∀ i j, i ≠ j → ∃ u ∈ E, u * (d i - d j) = 1) (i : Fin 4) :
    Matrix.single i i (1 : A) ∈ S := by
  fin_cases i
  · obtain ⟨u1, m1, e1⟩ := hu 0 1 (by decide)
    obtain ⟨u2, m2, e2⟩ := hu 0 2 (by decide)
    obtain ⟨u3, m3, e3⟩ := hu 0 3 (by decide)
    exact UpperTheory.V.Ws.single_diag_mem_of_inverse_differences_mem E S d hd hE 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      u1 u2 u3 m1 m2 m3 e1 e2 e3
  · obtain ⟨u1, m1, e1⟩ := hu 1 0 (by decide)
    obtain ⟨u2, m2, e2⟩ := hu 1 2 (by decide)
    obtain ⟨u3, m3, e3⟩ := hu 1 3 (by decide)
    exact UpperTheory.V.Ws.single_diag_mem_of_inverse_differences_mem E S d hd hE 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
      u1 u2 u3 m1 m2 m3 e1 e2 e3
  · obtain ⟨u1, m1, e1⟩ := hu 2 0 (by decide)
    obtain ⟨u2, m2, e2⟩ := hu 2 1 (by decide)
    obtain ⟨u3, m3, e3⟩ := hu 2 3 (by decide)
    exact UpperTheory.V.Ws.single_diag_mem_of_inverse_differences_mem E S d hd hE 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
      u1 u2 u3 m1 m2 m3 e1 e2 e3
  · obtain ⟨u1, m1, e1⟩ := hu 3 0 (by decide)
    obtain ⟨u2, m2, e2⟩ := hu 3 1 (by decide)
    obtain ⟨u3, m3, e3⟩ := hu 3 2 (by decide)
    exact UpperTheory.V.Ws.single_diag_mem_of_inverse_differences_mem E S d hd hE 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
      u1 u2 u3 m1 m2 m3 e1 e2 e3
end

set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {A Γ : Type} [CommRing A] [Group Γ] (E : Subring A) (r : Γ →* M4 A) (g0 : Γ), (∀ g, ∃ ν ∈ E, IsGSp ν (r g)) → (∀ g, (r g).trace ∈ E) → (r g0).IsDiag → (∀ i, r g0 i i ∈ E) → (∀ i j, i ≠ j → ∃ u ∈ E, u * (r g0 i i - r g0 j j) = 1) → mono r 0 ⊆ E := by
  intro A Γ _ _ E r g0 hν htr hdiag hE hu
  let S : Subalgebra E (M4 A) := Algebra.adjoin E (Set.range r)
  have hcl : ∀ y ∈ Submonoid.closure (Set.range r), ∃ g, r g = y := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, map_one r⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul r a b⟩
  have hsp : ∀ x ∈ S, x ∈ Submodule.span E (Submonoid.closure (Set.range r) : Set (M4 A)) := by
    intro x hx
    rw [← Algebra.adjoin_eq_span]
    exact hx
  have htrSp : ∀ x ∈ Submodule.span E (Submonoid.closure (Set.range r) : Set (M4 A)),
      Matrix.trace x ∈ E := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hcl y hy
      exact htr g
    | zero =>
      rw [Matrix.trace_zero]
      exact E.zero_mem
    | add y z _ _ hy hz =>
      rw [Matrix.trace_add]
      exact E.add_mem hy hz
    | smul c y _ hy =>
      show Matrix.trace ((c : A) • y) ∈ E
      rw [Matrix.trace_smul, smul_eq_mul]
      exact E.mul_mem c.2 hy
  have htrS : ∀ x ∈ S.toSubring, Matrix.trace x ∈ E := fun x hx => htrSp x (hsp x hx)
  have hadj0 : adj (0 : M4 A) = 0 := by
    have h0 := (grp A).2.2.2.1 0 0
    simpa using h0
  have hadjSp : ∀ x ∈ Submodule.span E (Submonoid.closure (Set.range r) : Set (M4 A)),
      adj x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hcl y hy
      obtain ⟨ν, hνE, hG⟩ := hν g
      have hinv : r g * r g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [(grp A).2.2.2.2.2.2.1 ν (r g) (r g⁻¹) hG hinv]
      exact S.smul_mem (Algebra.subset_adjoin ⟨g⁻¹, rfl⟩) (⟨ν, hνE⟩ : E)
    | zero =>
      rw [hadj0]
      exact S.zero_mem
    | add y z _ _ hy hz =>
      rw [(grp A).2.2.1]
      exact S.add_mem hy hz
    | smul c y _ hy =>
      show adj ((c : A) • y) ∈ S
      rw [(grp A).2.2.2.1]
      exact S.smul_mem hy c
  have hadjS : ∀ x ∈ S.toSubring, adj x ∈ S.toSubring := fun x hx => hadjSp x (hsp x hx)
  have hdg : Matrix.diagonal (fun i => r g0 i i) = r g0 := (Matrix.isDiag_iff_diagonal_diag _).1 hdiag
  have hsing : ∀ i, Matrix.single i i (1 : A) ∈ S.toSubring := by
    intro i
    refine UpperTheory.V.Ws.single_mem_of_diag E S (fun i => r g0 i i) ?_ hE hu i
    rw [hdg]
    exact Algebra.subset_adjoin ⟨g0, rfl⟩
  intro x hx
  obtain ⟨L, hL0, rfl⟩ := hx
  have hres := sxGma E S.toSubring hsing htrS hadjS (L.map fun a => (r a.1, a.2))
    (by
      intro y hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy
      exact Algebra.subset_adjoin ⟨a.1, rfl⟩)
    (by rw [List.map_map]; exact hL0)
  rw [List.map_map] at hres
  exact hres
end UpperTheory.V.Ws
