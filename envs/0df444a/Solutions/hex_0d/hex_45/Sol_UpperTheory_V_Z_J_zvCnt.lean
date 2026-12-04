-- Prove2me | solution 1 for UpperTheory.V.Z.J.zvCnt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:05:24.050484+00:00
-- url     : https://prove2.me/submissions/b3a0d829-f13a-4b68-87be-f23b04562274

import Definitions.hex_4b.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_CjFacts
import Definitions.hex_f3.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_AdicContinuousSumThree
import Definitions.hex_af.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_OkFin
import Definitions.hex_aa.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_LcOfKer
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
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
import Theorems.hex_00.hex_40.Thm_UpperTheory_V_B5_InPow_add
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_8a.hex_db.Thm_UpperTheory_V_Z_J_cjFacts
import Theorems.hex_f7.hex_9e.Thm_UpperTheory_V_Z_J_okFin
import Theorems.hex_65.hex_a9.Thm_UpperTheory_V_Z_J_triOk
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
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
private theorem lc_of_ker {D N : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [AddCommGroup N]
    (τ : Representation ℤ D N) (h : IsOpen (τ.ker : Set D)) : IsLocallyConstant fun s => τ s := by
  rw [IsLocallyConstant.iff_exists_open]
  intro s
  refine ⟨(fun y => s⁻¹ * y) ⁻¹' (τ.ker : Set D), h.preimage (continuous_mul_left s⁻¹), ?_, ?_⟩
  · show s⁻¹ * s ∈ τ.ker
    rw [inv_mul_cancel]
    exact one_mem _
  · intro y hy
    have hy' : τ (s⁻¹ * y) = 1 := hy
    calc τ y = τ (s * (s⁻¹ * y)) := by rw [mul_inv_cancel_left]
      _ = τ s * τ (s⁻¹ * y) := map_mul τ _ _
      _ = τ s := by rw [hy', mul_one]
private theorem cnt {D N : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [AddCommGroup N] [Finite N]
    (σ τ : Representation ℤ D N) (e : N ≃+ N) (he : ∀ s x, σ s (e x) = e (τ s x)) (h : IsOpen (τ.ker : Set D))
    (A : AddSubgroup (D → N)) [Finite A] (hA : (A : Set (D → N)) ⊆ Zc τ) (T : Set N)
    (hT : ∀ Y, (fun s => τ s Y - Y) ∈ A → Y ∈ T) :
    ∃ Z : AddSubgroup (D → N), (Z : Set (D → N)) = {z | ∃ z' ∈ A, ∃ Y, ∀ s, z s = e (z' s) + (σ s Y - Y)} ∧
      (Z : Set (D → N)) ⊆ Zc σ ∧ (∀ Y, (fun s => σ s Y - Y) ∈ Z) ∧
      Nat.card A * Nat.card N ≤ Nat.card Z * Nat.card T := by
  classical
  let ψ : ↥A × N →+ (D → N) :=
    { toFun := fun p => fun s => e ((p.1 : D → N) s) + (σ s p.2 - p.2)
      map_zero' := by
        funext s
        simp
      map_add' := by
        intro p q
        funext s
        simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, Pi.add_apply, map_add]
        abel }
  have hψ : ∀ p : ↥A × N, ∀ s, ψ p s = e ((p.1 : D → N) s) + (σ s p.2 - p.2) := fun p s => rfl
  have hlc : ∀ Y : N, IsLocallyConstant fun s => σ s Y := by
    intro Y
    have h1 : (fun s => σ s Y) = fun s => e (τ s (e.symm Y)) := by
      funext s
      rw [← he, AddEquiv.apply_symm_apply]
    rw [h1]
    exact (lc_of_ker τ h).comp fun f => e (f (e.symm Y))
  refine ⟨ψ.range, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨a, Y⟩, rfl⟩
      exact ⟨a, a.2, Y, fun s => rfl⟩
    · rintro ⟨z', hz', Y, hz⟩
      exact ⟨(⟨z', hz'⟩, Y), funext fun s => (hz s).symm⟩
  · rintro z ⟨⟨a, Y⟩, rfl⟩
    have ha := hA a.2
    refine ⟨?_, ?_⟩
    · have h2 : IsLocallyConstant fun s => e ((a : D → N) s) := ha.1.comp e
      exact h2.add ((hlc Y).sub (IsLocallyConstant.const Y))
    · intro s t
      simp only [hψ]
      rw [ha.2 s t]
      simp only [map_add, map_sub, he, map_mul, Module.End.mul_apply]
      abel
  · intro Y
    exact ⟨(0, Y), funext fun s => by simp [hψ]⟩
  · have hcard : Nat.card (↥A × N) = Nat.card ψ.range * Nat.card ψ.ker := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv]
    have key : ∀ p : ψ.ker, (fun s => τ s (-e.symm p.1.2) - -e.symm p.1.2) = (p.1.1 : D → N) := by
      rintro ⟨⟨a, Y⟩, hp⟩
      have hp' : ∀ s, e ((a : D → N) s) + (σ s Y - Y) = 0 := fun s => congrFun hp s
      show (fun s => τ s (-e.symm Y) - -e.symm Y) = (a : D → N)
      funext s
      apply e.injective
      simp only [map_sub, map_neg, AddEquiv.apply_symm_apply, ← he]
      rw [eq_neg_of_add_eq_zero_left (hp' s)]
      abel
    let f : ψ.ker → T := fun p => ⟨-e.symm p.1.2, hT _ (by rw [key p]; exact p.1.1.2)⟩
    have hf : Function.Injective f := by
      intro p q hpq
      have h2 : p.1.2 = q.1.2 := by
        have h3 : -e.symm p.1.2 = -e.symm q.1.2 := congrArg Subtype.val hpq
        exact e.symm.injective (neg_injective h3)
      have h1 : (p.1.1 : D → N) = q.1.1 := by
        rw [← key p, ← key q, h2]
      exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
    have hker : Nat.card ψ.ker ≤ Nat.card T := Nat.card_le_card_of_injective f hf
    calc Nat.card A * Nat.card N = Nat.card (↥A × N) := (Nat.card_prod _ _).symm
      _ = Nat.card ψ.range * Nat.card ψ.ker := hcard
      _ ≤ Nat.card ψ.range * Nat.card T := Nat.mul_le_mul_left _ hker
private theorem card_upT (R : Type) [Zero R] [Finite R] :
    Nat.card {Y : Matrix (Fin 3) (Fin 3) R | UpT Y} ≤ Nat.card R ^ 6 := by
  classical
  have hP : Nat.card {p : Fin 3 × Fin 3 // p.1 ≤ p.2} = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hinj : Function.Injective
      (fun Y : {Y : Matrix (Fin 3) (Fin 3) R | UpT Y} =>
        fun p : {p : Fin 3 × Fin 3 // p.1 ≤ p.2} => (Y : Matrix (Fin 3) (Fin 3) R) p.1.1 p.1.2) := by
    rintro ⟨Y, hY⟩ ⟨Y', hY'⟩ e
    apply Subtype.ext
    ext i j
    show Y i j = Y' i j
    by_cases hij : i ≤ j
    · exact congrFun e ⟨(i, j), hij⟩
    · have hji : j < i := lt_of_not_ge hij
      have h1 : UpT Y := hY
      have h2 : UpT Y' := hY'
      rw [h1 i j hji, h2 i j hji]
  calc Nat.card {Y : Matrix (Fin 3) (Fin 3) R | UpT Y}
      ≤ Nat.card ({p : Fin 3 × Fin 3 // p.1 ≤ p.2} → R) := Nat.card_le_card_of_injective _ hinj
    _ = Nat.card R ^ 6 := by rw [Nat.card_fun, hP]
private theorem ad_cj {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
    {F : Frame l (ResidueField O)} (B : Box F 3 O) (k : ℕ) (v : F.V) (s : F.Gv v)
    (X : Matrix (Fin 3) (Fin 3) (Ok l O k)) :
    adK B k (F.loc v s) (cjE ((boxK B k).g v) X) = cjE ((boxK B k).g v) (cj k (triOf B v) s X) := by
  have hr : (B.r (F.loc v s)).right = 1 := by
    rw [B.nu]
    exact (F.loc0 v s).2
  have e1 : ∀ A : GL (Fin 3) O, (↑A : Matrix (Fin 3) (Fin 3) O).map (Ideal.Quotient.mk (Ideal.span {(l : O) ^ k})) =
      ↑(GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(l : O) ^ k})) A) := fun A => rfl
  simp only [adK, Box.ad, adRep, GG.ad, boxK, Box.map, GG.map, cjE, cj, triOf, MonoidHom.comp_apply,
    MonoidHom.coe_mk, OneHom.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk, e1]
  show GG.adFun (m := 3) (R := Ok l O k) _ _ = _
  simp only [GG.adFun, GG.mat, SemidirectProduct.map_left, SemidirectProduct.map_right, MonoidHom.id_apply, hr,
    if_true, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc,
    Units.inv_mul_cancel_left, Units.mul_inv_cancel_left, Units.inv_mul, Units.mul_inv, Matrix.mul_one]
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
namespace UpperTheory.V.Z.J
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (F : Frame l (ResidueField O)) (C₀ : ℕ), F.Ok C₀ → (l : O) ≠ 0 → ∀ (ρ : NRep F 3 O) (B : Box F 3 O), UpperTheory.V.Fr.IsLift O ρ → B.Of ρ → B.Cont (maximalIdeal O) → ∀ k, 0 < k → ∀ v, (ZF (l := l) (F.Iv v) k (triOf B v)).Finite → ∃ Z : AddSubgroup (F.Gv v → Matrix (Fin 3) (Fin 3) (Ok l O k)), (Z : Set _) = Zv B k v ∧ (Z : Set _) ⊆ Zc ((adK B k).comp (F.loc v)) ∧ (∀ Y, (fun s => adK B k (F.loc v s) Y - Y) ∈ Z) ∧ (ZF (l := l) (F.Iv v) k (triOf B v)).ncard * Nat.card (Ok l O k) ^ 9 ≤ Nat.card Z * Nat.card (Ok l O k) ^ 6 := by
  intro l _ O _ _ _ _ _ F C₀ hF hl ρ B hlift hOf hCont k hk v hfin
  classical
  obtain ⟨hfinOk, -⟩ := okFin l O hl
  haveI : Finite (Ok l O k) := hfinOk k
  have htri := (triOk l O F C₀ hF hl ρ B hlift hOf hCont v).1
  obtain ⟨⟨ρc, hρc, hker⟩, -, -, -, hup⟩ := cjFacts l O (F.Gv v) (triOf B v) k hl htri
  let A : AddSubgroup (F.Gv v → Matrix (Fin 3) (Fin 3) (Ok l O k)) :=
    { carrier := ZF (l := l) (F.Iv v) k (triOf B v)
      add_mem' := by
        rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
        refine ⟨ha1.add hb1, ?_, ?_, ?_⟩
        · intro s s'
          simp only [Pi.add_apply]
          rw [ha2, hb2, ← hρc, ← hρc, ← hρc, map_add]
          abel
        · intro s i j hij
          simp only [Pi.add_apply, Matrix.add_apply, ha3 s i j hij, hb3 s i j hij, add_zero]
        · intro s hs i
          simp only [Pi.add_apply, Matrix.add_apply, ha4 s hs i, hb4 s hs i, add_zero]
      zero_mem' := by
        refine ⟨IsLocallyConstant.const 0, ?_, ?_, ?_⟩
        · intro s s'
          simp only [Pi.zero_apply]
          rw [← hρc, map_zero, add_zero]
        · intro s i j hij
          rfl
        · intro s hs i
          rfl
      neg_mem' := by
        rintro a ⟨ha1, ha2, ha3, ha4⟩
        refine ⟨ha1.neg, ?_, ?_, ?_⟩
        · intro s s'
          simp only [Pi.neg_apply]
          rw [ha2, ← hρc, ← hρc, map_neg, neg_add]
        · intro s i j hij
          simp only [Pi.neg_apply, Matrix.neg_apply, ha3 s i j hij, neg_zero]
        · intro s hs i
          simp only [Pi.neg_apply, Matrix.neg_apply, ha4 s hs i, neg_zero] }
  have hA : (A : Set (F.Gv v → Matrix (Fin 3) (Fin 3) (Ok l O k))) ⊆ Zc ρc := by
    rintro z ⟨h1, h2, -, -⟩
    exact ⟨h1, fun s t => by rw [h2, hρc]⟩
  haveI : Finite A := hfin.to_subtype
  have hT : ∀ Y, (fun s => ρc s Y - Y) ∈ A → Y ∈ {Y : Matrix (Fin 3) (Fin 3) (Ok l O k) | UpT Y} := by
    rintro Y ⟨-, -, h3, -⟩
    exact hup Y fun s => by
      have := h3 s
      simpa only [hρc] using this
  have he : ∀ s x, ((adK B k).comp (F.loc v)) s (cjE ((boxK B k).g v) x) =
      cjE ((boxK B k).g v) (ρc s x) := by
    intro s x
    rw [hρc]
    exact ad_cj B k v s x
  obtain ⟨Z, hZ1, hZ2, hZ3, hZ4⟩ := cnt _ ρc (cjE ((boxK B k).g v)) he hker A hA _ hT
  refine ⟨Z, ?_, hZ2, hZ3, ?_⟩
  · rw [hZ1]
    rfl
  · have hN : Nat.card (Matrix (Fin 3) (Fin 3) (Ok l O k)) = Nat.card (Ok l O k) ^ 9 := by
      show Nat.card (Fin 3 → Fin 3 → Ok l O k) = _
      rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]
    have hAc : Nat.card A = (ZF (l := l) (F.Iv v) k (triOf B v)).ncard :=
      Nat.card_coe_set_eq (ZF (l := l) (F.Iv v) k (triOf B v))
    have hTc := card_upT (Ok l O k)
    calc (ZF (l := l) (F.Iv v) k (triOf B v)).ncard * Nat.card (Ok l O k) ^ 9
        = Nat.card A * Nat.card (Matrix (Fin 3) (Fin 3) (Ok l O k)) := by rw [hAc, hN]
      _ ≤ Nat.card Z * Nat.card {Y : Matrix (Fin 3) (Fin 3) (Ok l O k) | UpT Y} := hZ4
      _ ≤ Nat.card Z * Nat.card (Ok l O k) ^ 6 := Nat.mul_le_mul_left _ hTc
end UpperTheory.V.Z.J
