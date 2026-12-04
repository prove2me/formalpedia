-- Prove2me | solution 1 for UpperTheory.V.GradeZeroInterpolatingElement.spanMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:53:01.116719+00:00
-- url     : https://prove2.me/submissions/aa67f28e-790b-4b7c-b424-90f42cbab4be

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SInternal
import Definitions.hex_bc.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresGrZeroIsCOOfMemMaximalIdeal
import Definitions.hex_48.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresMaximalIdealGrZeroEqSupSpanMonomials
import Definitions.hex_1a.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PartSpan
import Definitions.hex_2f.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PresNew
import Definitions.hex_44.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PresIndep
import Definitions.hex_21.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSpan
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_27.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpanMono
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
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
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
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
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_4e.hex_4b.Thm_UpperTheory_V_Alg_co_res
import Theorems.hex_6b.hex_ea.Thm_UpperTheory_V_Alg_co_span
import Theorems.hex_9a.hex_6a.Thm_UpperTheory_V_Alg_part_span
import Theorems.hex_01.hex_24.Thm_UpperTheory_V_Alg_pres_indep
import Theorems.hex_90.hex_a6.Thm_UpperTheory_V_Alg_pres_new
import Theorems.hex_86.hex_7b.Thm_UpperTheory_V_Alg_wPres_gr_zero_isCO_of_mem_maximalIdeal
import Theorems.hex_0a.hex_3e.Thm_UpperTheory_V_Alg_wPres_maximalIdeal_gr_zero_eq_sup_span_monomials
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_46.hex_83.Thm_UpperTheory_V_GradeZeroInterpolatingElement_sInternal
import Theorems.hex_2f.hex_87.Thm_UpperTheory_V_GradeZeroInterpolatingElement_wt_eq_zero
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
private theorem spanMono_prec_pi {R : Type} [CommRing R] (I : Ideal R) [IsPrecomplete I R] (r : ℕ) :
    IsPrecomplete I (Fin r → R) := by
  have key : ∀ (n : ℕ) (x : Fin r → R), x ∈ (I ^ n • ⊤ : Submodule R (Fin r → R)) ↔ ∀ i, x i ∈ I ^ n := by
    intro n x
    constructor
    · intro hx i
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha m _
        simpa using (I ^ n).mul_mem_right (m i) ha
      · intro y z hy hz
        simpa using add_mem hy hz
    · intro hx
      have hx' : x = ∑ i, x i • Pi.single i (1 : R) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hx']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i) Submodule.mem_top
  have hR : ∀ (n : ℕ) (a : R), a ∈ (I ^ n • ⊤ : Submodule R R) ↔ a ∈ I ^ n := by
    intro n a
    simp [smul_eq_mul, Ideal.mul_top]
  refine ⟨fun f hf => ?_⟩
  choose L hL using fun i : Fin r => IsPrecomplete.prec' (I := I) (M := R) (fun n => f n i)
    (fun {m n} hmn => by
      have h := hf hmn
      rw [SModEq.sub_mem] at h ⊢
      rw [hR]
      simpa using (key m _).1 h i)
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem, key]
  intro i
  have h := hL i n
  rw [SModEq.sub_mem, hR] at h
  simpa using h
private theorem spanMono_prec {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (I : Ideal R) [IsPrecomplete I R] : IsPrecomplete I M := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  haveI := spanMono_prec_pi I n
  have hmap : ∀ k, (I ^ k • ⊤ : Submodule R (Fin n → R)).map π = I ^ k • ⊤ := by
    intro k
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hπ]
  refine ⟨fun f hf => ?_⟩
  have hd : ∀ k, f (k + 1) - f k ∈ (I ^ k • ⊤ : Submodule R M) := by
    intro k
    have h := (hf (Nat.le_succ k)).symm
    rw [SModEq.sub_mem] at h
    exact h
  have hlift : ∀ k, ∃ e, e ∈ (I ^ k • ⊤ : Submodule R (Fin n → R)) ∧ π e = f (k + 1) - f k := by
    intro k
    have h := hd k
    rw [← hmap k] at h
    obtain ⟨e, he, hpe⟩ := h
    exact ⟨e, he, hpe⟩
  choose e he hpe using hlift
  obtain ⟨g0, hg0⟩ := hπ (f 0)
  let g : ℕ → (Fin n → R) := fun m => g0 + ∑ k ∈ Finset.range m, e k
  have hg : ∀ m, π (g m) = f m := by
    intro m
    induction m with
    | zero => simp [g, hg0]
    | succ m ih =>
      simp only [g, Finset.sum_range_succ, map_add] at ih ⊢
      rw [← add_assoc, ih, hpe]
      abel
  have hcau : ∀ {a b : ℕ}, a ≤ b → g a ≡ g b [SMOD (I ^ a • ⊤ : Submodule R (Fin n → R))] := by
    intro a b hab
    rw [SModEq.sub_mem]
    have hs : g a - g b = -∑ k ∈ Finset.Ico a b, e k := by
      simp only [g]
      rw [← Finset.sum_range_add_sum_Ico _ hab]
      abel
    rw [hs, neg_mem_iff]
    exact Submodule.sum_mem _ fun k hk => Submodule.pow_smul_top_le I _ (Finset.mem_Ico.1 hk).1 (he k)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) g hcau
  refine ⟨π L, fun m => ?_⟩
  have h := hL m
  rw [SModEq.sub_mem] at h ⊢
  rw [← hmap m]
  exact ⟨_, h, by rw [map_sub, hg]⟩
private theorem exists_pow_mem_map_maxIdeal_of_monic_aeval_mem {O B : Type} [CommRing O] [IsLocalRing O] [CommRing B] [IsLocalRing B]
    [Algebra O B] (x : B) (hx : x ∈ maximalIdeal B)
    (hJ : (maximalIdeal O).map (algebraMap O B) ≤ maximalIdeal B) :
    ∀ (d m : ℕ) (p : Polynomial O), p.Monic → p.natDegree = d →
      x ^ m * Polynomial.aeval x p ∈ (maximalIdeal O).map (algebraMap O B) →
      ∃ n : ℕ, x ^ n ∈ (maximalIdeal O).map (algebraMap O B) := by
  intro d
  induction d with
  | zero =>
    intro m p hp hd h
    refine ⟨m, ?_⟩
    rw [Polynomial.eq_one_of_monic_natDegree_zero hp hd] at h
    simpa using h
  | succ d ih =>
    intro m p hp hd h
    have hq : p.divX.Monic := by
      unfold Polynomial.Monic Polynomial.leadingCoeff
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, Polynomial.coeff_divX, hd]
      have h1 := hp.coeff_natDegree
      rw [hd] at h1
      simpa using h1
    have hqd : p.divX.natDegree = d := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hd]
      simp
    have hsplit : Polynomial.aeval x p =
        x * Polynomial.aeval x p.divX + algebraMap O B (p.coeff 0) := by
      have h0 := congrArg (Polynomial.aeval x) (Polynomial.X_mul_divX_add p)
      simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      exact h0.symm
    by_cases hc : p.coeff 0 ∈ maximalIdeal O
    · apply ih (m + 1) p.divX hq hqd
      have h2 : x ^ m * algebraMap O B (p.coeff 0) ∈ (maximalIdeal O).map (algebraMap O B) :=
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hc)
      have h3 := Ideal.sub_mem _ h h2
      rw [hsplit] at h3
      convert h3 using 1
      ring
    · have hc0 : IsUnit (p.coeff 0) := by
        by_contra h'
        exact hc ((IsLocalRing.mem_maximalIdeal _).2 h')
      have hcu : IsUnit (algebraMap O B (p.coeff 0)) := hc0.map _
      have hu : IsUnit (x * Polynomial.aeval x p.divX + algebraMap O B (p.coeff 0)) := by
        by_contra h'
        have hm1 : x * Polynomial.aeval x p.divX + algebraMap O B (p.coeff 0) ∈ maximalIdeal B :=
          (IsLocalRing.mem_maximalIdeal _).2 h'
        have hm2 : x * Polynomial.aeval x p.divX ∈ maximalIdeal B := Ideal.mul_mem_right _ _ hx
        have hm3 := Ideal.sub_mem _ hm1 hm2
        rw [add_sub_cancel_left] at hm3
        exact (IsLocalRing.mem_maximalIdeal _).1 hm3 hcu
      refine ⟨m, ?_⟩
      rw [hsplit] at h
      exact (Ideal.mul_unit_mem_iff_mem _ hu).1 h
private theorem spanMono_top {O B : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    [CommRing B] [Algebra O B] [IsCO O B] (A : Subalgebra O B) [Module.Finite O A] (u : Set B) (hu : u ⊆ A)
    (hm : maximalIdeal B = (maximalIdeal O).map (algebraMap O B) ⊔ Ideal.span u) : ∀ b, b ∈ A := by
  classical
  have hJm : (maximalIdeal O).map (algebraMap O B) ≤ maximalIdeal B := by
    rw [hm]
    exact le_sup_left
  have hum : ∀ x ∈ u, x ∈ maximalIdeal B := by
    intro x hx
    rw [hm]
    exact Ideal.mem_sup_right (Ideal.subset_span hx)
  have hnil : ∀ x ∈ u, ∃ n : ℕ, x ^ n ∈ (maximalIdeal O).map (algebraMap O B) := by
    intro x hx
    have hint : IsIntegral O (⟨x, hu hx⟩ : A) := Algebra.IsIntegral.isIntegral _
    obtain ⟨p, hp, hpx⟩ := hint
    have h0 : Polynomial.aeval (⟨x, hu hx⟩ : A) p = 0 := hpx
    have h1 : Polynomial.aeval x p = 0 := by
      have h2 := congrArg A.val h0
      rw [← Polynomial.aeval_algHom_apply] at h2
      simpa using h2
    refine exists_pow_mem_map_maxIdeal_of_monic_aeval_mem x (hum x hx) hJm _ 0 p hp rfl ?_
    rw [h1, mul_zero]
    exact Ideal.zero_mem _
  have hrad : Ideal.span u ≤ ((maximalIdeal O).map (algebraMap O B)).radical := by
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨n, hn⟩ := hnil x hx
    exact ⟨n, hn⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  let Q : ℕ → Submodule O B := fun k =>
    Subalgebra.toSubmodule A ⊔ (((maximalIdeal O).map (algebraMap O B)) ⊔ Ideal.span u ^ k).restrictScalars O
  have hQ : ∀ k, ∀ b : B, b ∈ Q k := by
    intro k
    induction k with
    | zero =>
      intro b
      apply Submodule.mem_sup_right
      simp
    | succ k ih =>
      have hP : ∀ y ∈ Ideal.span u, ∀ b : B, b * y ∈ Q (k + 1) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
          intro b
          obtain ⟨a, ha, t, ht, rfl⟩ := Submodule.mem_sup.1 (ih b)
          rw [add_mul]
          refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
          · exact A.mul_mem ha (hu hx)
          · have hmul : t * x ∈ (((maximalIdeal O).map (algebraMap O B)) ⊔ Ideal.span u ^ k) * Ideal.span u :=
              Ideal.mul_mem_mul ht (Ideal.subset_span hx)
            rw [Ideal.sup_mul] at hmul
            have hle : ((maximalIdeal O).map (algebraMap O B)) * Ideal.span u ⊔ Ideal.span u ^ k * Ideal.span u ≤
                ((maximalIdeal O).map (algebraMap O B)) ⊔ Ideal.span u ^ (k + 1) :=
              sup_le_sup (by first | exact Ideal.mul_le_right | exact Ideal.mul_le_left) (le_of_eq (pow_succ _ _).symm)
            exact hle hmul
        | zero =>
          intro b
          rw [mul_zero]
          exact Submodule.zero_mem _
        | add y z _ _ hy hz =>
          intro b
          rw [mul_add]
          exact Submodule.add_mem _ (hy b) (hz b)
        | smul c y _ hy =>
          intro b
          rw [smul_eq_mul, ← mul_assoc]
          exact hy (b * c)
      intro b
      obtain ⟨c, hc⟩ := IsCO.res_surj (O := O) b
      rw [hm] at hc
      obtain ⟨j, hj, s, hs, hjs⟩ := Submodule.mem_sup.1 hc
      have hb : b = algebraMap O B c + j + s := by
        rw [add_assoc, hjs]
        ring
      rw [hb]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.mem_sup_left (A.algebraMap_mem c)
      · exact Submodule.mem_sup_right (Ideal.mem_sup_left hj)
      · simpa using hP s hs 1
  haveI : IsPrecomplete (maximalIdeal O) A := spanMono_prec (maximalIdeal O)
  haveI : IsAdicComplete (maximalIdeal B) B := IsCO.complete (O := O)
  haveI : IsHausdorff (maximalIdeal O) B := by
    refine ⟨fun x hx => IsHausdorff.haus' (I := maximalIdeal B) x fun n => ?_⟩
    have h := hx n
    rw [SModEq.zero] at h ⊢
    rw [Ideal.smul_top_eq_map] at h
    have h' : x ∈ (maximalIdeal O ^ n).map (algebraMap O B) := h
    rw [Ideal.map_pow] at h'
    have h'' : x ∈ maximalIdeal B ^ n := Ideal.pow_right_mono hJm n h'
    simpa [smul_eq_mul, Ideal.mul_top] using h''
  have hsurj : Function.Surjective (A.val.toLinearMap : A →ₗ[O] B) := by
    apply surjective_of_mkQ_comp_surjective (I := maximalIdeal O)
    intro y
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨a, ha, t, ht, hat⟩ := Submodule.mem_sup.1 (hQ N b)
    have ht' : t ∈ (maximalIdeal O).map (algebraMap O B) := by
      have ht2 : t ∈ ((maximalIdeal O).map (algebraMap O B)) ⊔ Ideal.span u ^ N := ht
      exact (sup_le le_rfl hN) ht2
    refine ⟨⟨a, ha⟩, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, AlgHom.toLinearMap_apply,
      Subalgebra.coe_val]
    rw [Submodule.Quotient.eq, Ideal.smul_top_eq_map]
    have : a - b = -t := by rw [← hat]; ring
    rw [this]
    exact Submodule.neg_mem _ ht'
  intro b
  obtain ⟨a, ha⟩ := hsurj b
  rw [← ha]
  exact a.2
private theorem spanMono_parts {O X R : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X]
    [CommRing R] [Algebra O R] [IsCO O R] (W : WPres O X R) (hz : ∀ s, W.z s ∈ maximalIdeal R)
    (N : X → Submodule O R) [SetLike.GradedMonoid N] (hN : ∀ s, W.z s ∈ N (W.wt s))
    (A : Subalgebra O R) [Module.Finite O A] (hA : ∀ x, x ∈ A ↔ x ∈ N 0) (w : X) : W.part w ≤ N w := by
  classical
  haveI := wPres_gr_zero_isCO_of_mem_maximalIdeal O X R W hz
  obtain ⟨-, u, hu, hmu⟩ := wPres_maximalIdeal_gr_zero_eq_sup_span_monomials O X R W hz
  have hmono : ∀ n : W.σ →₀ ℕ, W.π (MvPowerSeries.monomial n 1) ∈ N (Finsupp.weight W.wt n) := by
    intro n
    induction n using Finsupp.induction with
    | zero =>
      rw [MvPowerSeries.monomial_zero_one, map_one, map_zero]
      exact SetLike.one_mem_graded N
    | single_add a b f _ _ ih =>
      have hw : Finsupp.weight W.wt (Finsupp.single a b + f) = b • W.wt a + Finsupp.weight W.wt f := by
        rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      rw [hw, ← one_mul (1 : O), ← MvPowerSeries.monomial_mul_monomial, ← MvPowerSeries.X_pow_eq,
        map_mul, map_pow]
      exact SetLike.mul_mem_graded (SetLike.pow_mem_graded b (hN a)) ih
  have hprod : ∀ n : W.σ →₀ ℕ, (n.prod fun s k => W.z s ^ k) ∈ N (Finsupp.weight W.wt n) := by
    intro n
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]
    exact SetLike.prod_mem_graded _ _ _ fun s _ => SetLike.pow_mem_graded _ (hN s)
  let A' : Subalgebra O ↥(W.gr 0) :=
    { carrier := {b | ((b : W.A) : R) ∈ A}
      mul_mem' := fun {a b} ha hb => A.mul_mem ha hb
      one_mem' := A.one_mem
      add_mem' := fun {a b} ha hb => A.add_mem ha hb
      zero_mem' := A.zero_mem
      algebraMap_mem' := fun c => A.algebraMap_mem c }
  let φ : A' →ₗ[O] A :=
    { toFun := fun x => ⟨(((x : ↥(W.gr 0)) : W.A) : R), x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : Module.Finite O A' := Module.Finite.of_injective φ (by
    intro x y h
    have h' := congrArg (fun t : A => (t : R)) h
    exact Subtype.ext (Subtype.ext (Subtype.ext h')))
  have hall := spanMono_top (O := O) (B := ↥(W.gr 0)) A' (↑u) (by
    intro b hb
    obtain ⟨n, -, hn0, hbn⟩ := hu b hb
    show ((b : W.A) : R) ∈ A
    rw [hA, hbn]
    have h1 := hprod n
    rwa [hn0] at h1) hmu
  have h0 : ∀ x ∈ W.part 0, x ∈ N 0 := by
    intro x hx
    have hxA := W.part_le_A hx
    have h1 := hall ⟨⟨x, hxA⟩, (show (⟨x, hxA⟩ : W.A) ∈ W.gr 0 from hx)⟩
    exact (hA x).1 h1
  intro x hx
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨μ, hμS, hμ⟩ := part_span O R X W {n | Finsupp.weight W.wt n = w} w (fun n hn => hn)
  obtain ⟨b, hb, rfl⟩ := hμ f (fun n hn => hf n hn)
  rw [AlgHom.toLinearMap_apply, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [map_mul]
  have hw : Finsupp.weight W.wt m = w := hμS hm
  have h2 := SetLike.mul_mem_graded (h0 _ ⟨b m, hb m, rfl⟩) (hmono m)
  rwa [zero_add, hw] at h2
private theorem spanMono_lift {O R H : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [CommRing R] [Algebra O R] [IsCO O R] [Group H] [TopologicalSpace H]
    (W : WPres O (ℤ × ℤ) R) (hz : ∀ s, W.z s ∈ maximalIdeal R) {rbar : H →* M4 (ResidueField O)}
    (hbar : ∀ g i j, i ≠ j → rbar g i j = 0) (r : Lift O rbar R) (hgen : r.Generates)
    (hr : ∀ g i j, r.hom g i j ∈ W.part (wt i j))
    (hfin : Module.Finite O (Algebra.adjoin O (mono r.hom 0))) (w : ℤ × ℤ) :
    W.part w = Submodule.span O (mono r.hom w) := by
  classical
  have hm1 : ∀ {v1 v2 : ℤ × ℤ} {x y : R}, x ∈ mono r.hom v1 → y ∈ mono r.hom v2 →
      x * y ∈ mono r.hom (v1 + v2) := by
    rintro v1 v2 x y ⟨L1, hL1, rfl⟩ ⟨L2, hL2, rfl⟩
    exact ⟨L1 ++ L2, by simp [List.sum_append, hL1, hL2], by simp [List.prod_append]⟩
  have hm2 : (1 : R) ∈ mono r.hom 0 := ⟨[], by simp, by simp⟩
  have hm3 : ∀ g a b, r.hom g a b ∈ mono r.hom (wt a b) := fun g a b => ⟨[(g, a, b)], by simp, by simp⟩
  have hmulN : ∀ {v1 v2 : ℤ × ℤ} {x y : R}, x ∈ Submodule.span O (mono r.hom v1) →
      y ∈ Submodule.span O (mono r.hom v2) → x * y ∈ Submodule.span O (mono r.hom (v1 + v2)) := by
    intro v1 v2 x y hx hy
    have hxy := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at hxy
    refine Submodule.span_mono ?_ hxy
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hm1 ha hb
  haveI : SetLike.GradedMonoid (fun v => Submodule.span O (mono r.hom v)) :=
    { one_mem := Submodule.subset_span hm2
      mul_mem := fun v1 v2 x y hx hy => hmulN hx hy }
  have hlist : ∀ L : List (H × Fin 4 × Fin 4), (L.map (fun a => r.hom a.1 a.2.1 a.2.2)).prod ∈
      W.part (L.map (fun a => wt a.2.1 a.2.2)).sum := by
    intro L
    induction L with
    | nil => simpa using SetLike.one_mem_graded W.part
    | cons a L ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact SetLike.mul_mem_graded (hr a.1 a.2.1 a.2.2) ih
  have h1W : (1 : R) ∈ W.part 0 := SetLike.one_mem_graded W.part
  choose c hc using fun t : H × Fin 4 × Fin 4 => IsCO.res_surj (O := O) (r.hom t.1 t.2.1 t.2.2)
  let z' : H × Fin 4 × Fin 4 → R := fun t =>
    if t.2.1 = t.2.2 then r.hom t.1 t.2.1 t.2.2 - algebraMap O R (c t) else r.hom t.1 t.2.1 t.2.2
  have hz'max : ∀ t, z' t ∈ maximalIdeal R := by
    rintro ⟨g, a, b⟩
    by_cases hab : a = b
    · subst hab
      dsimp only [z']
      rw [if_pos rfl]
      exact hc (g, a, a)
    · dsimp only [z']
      rw [if_neg hab, ← res_eq_zero_iff O R, r.red, hbar g a b hab]
  have hz'part : ∀ t, z' t ∈ W.part (wt t.2.1 t.2.2) := by
    rintro ⟨g, a, b⟩
    by_cases hab : a = b
    · subst hab
      dsimp only [z']
      rw [if_pos rfl]
      refine Submodule.sub_mem _ (hr g a a) ?_
      rw [(wt_eq_zero a a).2 rfl, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ h1W
    · dsimp only [z']
      rw [if_neg hab]
      exact hr g a b
  have hz'N : ∀ t, z' t ∈ Submodule.span O (mono r.hom (wt t.2.1 t.2.2)) := by
    rintro ⟨g, a, b⟩
    by_cases hab : a = b
    · subst hab
      dsimp only [z']
      rw [if_pos rfl]
      refine Submodule.sub_mem _ (Submodule.subset_span (hm3 g a a)) ?_
      rw [(wt_eq_zero a a).2 rfl, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hm2)
    · dsimp only [z']
      rw [if_neg hab]
      exact Submodule.subset_span (hm3 g a b)
  haveI : IsCO O (DualNumber (ResidueField O)) := (co_res O).2
  have hcot : maximalIdeal R ≤ Ideal.span (Set.range z') ⊔ Ideal.map (Algebra.ofId O R) (maximalIdeal O) ⊔
      maximalIdeal R ^ 2 := by
    refine co_span O R O (Algebra.ofId O R) (Set.range z') ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact hz'max t
    · intro f f' _ hs
      apply hgen _ f f'
      apply Lift.ext
      refine MonoidHom.ext fun g => Matrix.ext fun a b => ?_
      have hfs := hs _ ⟨(g, a, b), rfl⟩
      show f (r.hom g a b) = f' (r.hom g a b)
      by_cases hab : a = b
      · subst hab
        dsimp only [z'] at hfs
        rw [if_pos rfl, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes] at hfs
        exact sub_left_inj.1 hfs
      · dsimp only [z'] at hfs
        rwa [if_neg hab] at hfs
  have hcot' : maximalIdeal R ≤ Ideal.span (Set.range z') ⊔ Ideal.map (algebraMap O R) (maximalIdeal O) ⊔
      maximalIdeal R ^ 2 := hcot
  obtain ⟨U, hUsub, hUspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range z')).1
      (IsNoetherian.noetherian (Submodule.span R (Set.range z')))
  have hidx : ∀ s : U, ∃ t, z' t = s := fun s => hUsub s.2
  choose idx hidx' using hidx
  let z'' : U → R := fun s => z' (idx s)
  let wt'' : U → ℤ × ℤ := fun s => wt (idx s).2.1 (idx s).2.2
  have h2 : maximalIdeal R ≤ Ideal.span (Set.range z'') ⊔ Ideal.map (algebraMap O R) (maximalIdeal O) ⊔
      maximalIdeal R ^ 2 := by
    refine hcot'.trans (sup_le_sup_right (sup_le_sup_right ?_ _) _)
    change Submodule.span R (Set.range z') ≤ Submodule.span R (Set.range z'')
    rw [hUspan]
    refine Submodule.span_mono ?_
    intro x hx
    exact ⟨⟨x, hx⟩, hidx' ⟨x, hx⟩⟩
  obtain ⟨W', e, he⟩ := pres_new O (ℤ × ℤ) R W hz U wt'' z'' (fun s => ⟨hz'max _, hz'part _⟩) h2
  have hzW' : ∀ s, W'.z s ∈ maximalIdeal R := by
    intro s
    obtain ⟨t, rfl⟩ := e.surjective s
    rw [(he t).1]
    exact hz'max _
  have hpW' : ∀ s, W'.z s ∈ W.part (W'.wt s) := by
    intro s
    obtain ⟨t, rfl⟩ := e.surjective s
    rw [(he t).1, (he t).2]
    exact hz'part _
  have hNW' : ∀ s, W'.z s ∈ Submodule.span O (mono r.hom (W'.wt s)) := by
    intro s
    obtain ⟨t, rfl⟩ := e.surjective s
    rw [(he t).1, (he t).2]
    exact hz'N _
  haveI := hfin
  have hAeq : ∀ x, x ∈ Algebra.adjoin O (mono r.hom 0) ↔ x ∈ Submodule.span O (mono r.hom 0) := by
    intro x
    constructor
    · intro hx
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact Submodule.subset_span hy
      | algebraMap d =>
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hm2)
      | add y y' _ _ hy hy' => exact Submodule.add_mem _ hy hy'
      | mul y y' _ _ hy hy' => simpa using hmulN hy hy'
    · intro hx
      exact (Submodule.span_le.2 Algebra.subset_adjoin :
        Submodule.span O (mono r.hom 0) ≤ Subalgebra.toSubmodule (Algebra.adjoin O (mono r.hom 0))) hx
  have hle := spanMono_parts W' hzW' (fun v => Submodule.span O (mono r.hom v)) hNW'
    (Algebra.adjoin O (mono r.hom 0)) hAeq w
  rw [pres_indep O (ℤ × ℤ) R W hz W' hzW' hpW' w] at hle
  refine le_antisymm hle ?_
  rw [Submodule.span_le]
  rintro x ⟨L, rfl, rfl⟩
  exact hlist L
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, D.Fin0 → ∀ w, M.sPart w = Submodule.span c.O (mono M.ru.hom w) := by
  intro Ω _ _ _ l _ c D hD M hF w
  obtain ⟨-, -, WS, hW, hz⟩ := sInternal D hD M
  rw [← hW]
  refine spanMono_lift WS hz (fun g i j h => ?_) M.ru M.gen (fun g i j => ?_) (hF M.S M.ru M.pt) w
  · show residue c.O (Matrix.diagonal _ i j) = 0
    rw [Matrix.diagonal_apply_ne _ h, map_zero]
  · rw [hW]
    exact M.entry_mem g i j
end UpperTheory.V.GradeZeroInterpolatingElement
