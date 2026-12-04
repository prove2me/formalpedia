-- Prove2me | solution 1 for UpperTheory.V.Ws.X1.spDims
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:09:19.806513+00:00
-- url     : https://prove2.me/submissions/ceaeb5e2-c817-4058-9a27-a9c3a7c2d1e9

import Definitions.hex_d2.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
import Definitions.hex_81.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_SpDims
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_54.hex_33.Thm_UpperTheory_V_GradeZeroInterpolatingElement_grp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing UpperTheory.V UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws.X1
variable {k : Type} [Field k]
private theorem ent (X : sp4 k) (i j : Fin 4) : (sgn i * sgn j) • X.1 j.rev i.rev = -X.1 i j := by
  have h : adj X.1 = -X.1 := X.2
  have h' := congrFun (congrFun h i) j
  rwa [adj_apply, Matrix.neg_apply] at h'
private theorem cj_one (X : M4 k) : adj 1 * X * 1 = X := by
  rw [(grp k).2.2.2.2.1, one_mul, mul_one]
private theorem mem_borel_identity_iff_upper (X : sp4 k) : X ∈ bor (1 : M4 k) ↔ IsUp X.1 := by
  show IsUp (adj 1 * X.1 * 1) ↔ _
  rw [cj_one]
private theorem mem_nilradical_identity_iff (X : sp4 k) : X ∈ nil (1 : M4 k) ↔ ∀ i j, i ≤ j → X.1 i j = 0 := by
  show (∀ i j, i ≤ j → (adj 1 * X.1 * 1 : M4 k) i j = 0) ↔ _
  rw [cj_one]
private theorem bor_eq (n : M4 k) (hn : IsGSp 1 n) : bor n = (bor 1).comap (cjE n hn : sp4 k →ₗ[k] sp4 k) := by
  ext X
  rw [Submodule.mem_comap, mem_borel_identity_iff_upper]
  rfl
private theorem nil_eq (n : M4 k) (hn : IsGSp 1 n) : nil n = (nil 1).comap (cjE n hn : sp4 k →ₗ[k] sp4 k) := by
  ext X
  rw [Submodule.mem_comap, mem_nilradical_identity_iff]
  rfl
private theorem compl1 : IsCompl (bor (1 : M4 k)) (nil 1) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro X h1 h2
    rw [mem_borel_identity_iff_upper] at h1
    rw [mem_nilradical_identity_iff] at h2
    apply Subtype.ext
    ext i j
    rcases lt_or_ge j i with h | h
    · exact h1 i j h
    · exact h2 i j h
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    let L : M4 k := Matrix.of fun i j => if j < i then X.1 i j else 0
    have hL : L ∈ sp4 k := by
      show adj L = -L
      ext i j
      rw [adj_apply, Matrix.neg_apply]
      simp only [L, Matrix.of_apply, Fin.rev_lt_rev]
      split_ifs with h
      · exact ent X i j
      · simp
    have hU : X.1 - L ∈ sp4 k := Submodule.sub_mem _ X.2 hL
    rw [Submodule.mem_sup]
    refine ⟨⟨X.1 - L, hU⟩, ?_, ⟨L, hL⟩, ?_, ?_⟩
    · rw [mem_borel_identity_iff_upper]
      intro i j h
      simp [L, h]
    · rw [mem_nilradical_identity_iff]
      intro i j h
      simp [L, not_lt.mpr h]
    · apply Subtype.ext
      simp
private theorem up_mem (a b c d e f : k) : (!![a, c, d, e; 0, b, f, d; 0, 0, -b, -c; 0, 0, 0, -a] : M4 k) ∈ sp4 k := by
  show adj _ = -_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj_apply, sgn, Fin.rev]
private theorem up_zero (X : sp4 k) (hu : IsUp X.1) (h0 : X.1 0 0 = 0) (h1 : X.1 1 1 = 0) (h2 : X.1 0 1 = 0)
    (h3 : X.1 0 2 = 0) (h4 : X.1 0 3 = 0) (h5 : X.1 1 2 = 0) : X = 0 := by
  apply Subtype.ext
  ext i j
  have e := ent X i j
  fin_cases i <;> fin_cases j <;> simp [sgn, Fin.rev, h0, h1, h2, h3, h4, h5] at e ⊢ <;>
    first
    | exact hu _ _ (by decide)
    | exact e
    | exact neg_eq_zero.mp e.symm
    | skip
private theorem bor1 : Module.finrank k (bor (1 : M4 k)) = 6 := by
  let f : bor (1 : M4 k) →ₗ[k] (Fin 6 → k) :=
    { toFun := fun X => ![X.1.1 0 0, X.1.1 1 1, X.1.1 0 1, X.1.1 0 2, X.1.1 0 3, X.1.1 1 2]
      map_add' := fun X Y => by
        ext t
        fin_cases t <;> rfl
      map_smul' := fun c X => by
        ext t
        fin_cases t <;> rfl }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have hc : ∀ t, f X t = 0 := fun t => congrFun hX t
    exact Subtype.ext (up_zero X.1 ((mem_borel_identity_iff_upper X.1).mp X.2) (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5))
  have hsurj : Function.Surjective f := by
    intro v
    refine ⟨⟨⟨!![v 0, v 2, v 3, v 4; 0, v 1, v 5, v 3; 0, 0, -v 1, -v 2; 0, 0, 0, -v 0],
      up_mem _ _ _ _ _ _⟩, ?_⟩, ?_⟩
    · rw [mem_borel_identity_iff_upper]
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · ext t
      fin_cases t <;> rfl
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩), Module.finrank_fin_fun]
private theorem tor2 : Module.finrank k (tor k) = 2 := by
  let f : tor k →ₗ[k] (Fin 2 → k) :=
    { toFun := fun X => ![X.1.1 0 0, X.1.1 1 1]
      map_add' := fun X Y => by
        ext t
        fin_cases t <;> rfl
      map_smul' := fun c X => by
        ext t
        fin_cases t <;> rfl }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have h0 : X.1.1 0 0 = 0 := congrFun hX 0
    have h1 : X.1.1 1 1 = 0 := congrFun hX 1
    have hd : Matrix.IsDiag X.1.1 := X.2
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    have e := ent X.1 i j
    fin_cases i <;> fin_cases j <;> simp [sgn, Fin.rev, h0, h1] at e ⊢ <;>
      first
      | exact hd (by decide)
      | exact e
      | exact neg_eq_zero.mp e.symm
  have hsurj : Function.Surjective f := by
    intro v
    refine ⟨⟨⟨!![v 0, 0, 0, 0; 0, v 1, 0, 0; 0, 0, -v 1, -0; 0, 0, 0, -v 0],
      up_mem _ _ _ _ _ _⟩, ?_⟩, ?_⟩
    · show Matrix.IsDiag _
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · ext t
      fin_cases t <;> rfl
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩), Module.finrank_fin_fun]
end UpperTheory.V.Ws.X1
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws.X1
theorem _root_.solution :
    ∀ (k : Type) [Field k], (2 : k) ≠ 0 → Module.finrank k (tor k) = 2 ∧ ∀ n : M4 k, IsGSp 1 n → Module.finrank k (bor n) = 6 ∧ IsCompl (bor n) (nil n) := by
  intro k _ _
  refine ⟨X1.tor2, fun n hn => ⟨?_, ?_⟩⟩
  · have hm : (bor (1 : M4 k)).map ((X1.cjE n hn).symm : sp4 k →ₗ[k] sp4 k)
        = (bor 1).comap (X1.cjE n hn : sp4 k →ₗ[k] sp4 k) :=
      Submodule.map_equiv_eq_comap_symm _ _
    rw [X1.bor_eq n hn, ← hm, LinearEquiv.finrank_map_eq, X1.bor1]
  · rw [X1.bor_eq n hn, X1.nil_eq n hn]
    exact (Submodule.orderIsoMapComap (X1.cjE n hn)).symm.isCompl X1.compl1
end UpperTheory.V.Ws.X1
