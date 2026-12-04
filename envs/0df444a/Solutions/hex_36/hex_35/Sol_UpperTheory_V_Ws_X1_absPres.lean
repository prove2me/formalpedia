-- Prove2me | solution 1 for UpperTheory.V.Ws.X1.absPres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:49.074368+00:00
-- url     : https://prove2.me/submissions/58bf7ef5-c04c-4099-a155-80b5233842b7

import Definitions.hex_34.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_ObWeak
import Definitions.hex_18.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_ContConj
import Definitions.hex_ac.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_Descend
import Definitions.hex_43.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_TanInj
import Definitions.hex_ab.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_ConeTan
import Definitions.hex_81.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_SpDims
import Definitions.hex_5f.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_AdFacts
import Definitions.hex_79.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ObsPres
import Definitions.hex_d2.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
import Definitions.hex_0e.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_AbsPres
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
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
import Theorems.hex_bd.hex_a3.Thm_UpperTheory_V_Alg_obs_pres
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_e0.hex_bd.Thm_UpperTheory_V_Ws_X1_adFacts
import Theorems.hex_02.hex_bd.Thm_UpperTheory_V_Ws_X1_coneTan
import Theorems.hex_b9.hex_b8.Thm_UpperTheory_V_Ws_X1_descend
import Theorems.hex_0d.hex_26.Thm_UpperTheory_V_Ws_X1_obWeak
import Theorems.hex_4b.hex_cd.Thm_UpperTheory_V_Ws_X1_sect
import Theorems.hex_17.hex_c3.Thm_UpperTheory_V_Ws_X1_spDims
import Theorems.hex_ec.hex_22.Thm_UpperTheory_V_Ws_X1_tanInj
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
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing UpperTheory.V UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
private theorem ap_lc {Γ R : Type} [TopologicalSpace Γ] [CommRing R] {f : Γ → R}
    (h : AdicCont (⊥ : Ideal R) f) : IsLocallyConstant f := by
  refine IsLocallyConstant.desc f (Ideal.Quotient.mk ((⊥ : Ideal R) ^ 1)) (h 1) fun x y hxy => ?_
  have := Ideal.Quotient.eq.1 hxy
  rwa [pow_one, Ideal.mem_bot, sub_eq_zero] at this
private theorem ap_mul {Γ R : Type} [TopologicalSpace Γ] [CommRing R] {I : Ideal R} {f g : Γ → R}
    (hf : AdicCont I f) (hg : AdicCont I g) : AdicCont I fun x => f x * g x := fun N => by
  simp only [map_mul]
  exact (hf N).mul (hg N)
private theorem ap_haus (R : Type) [CommRing R] : IsHausdorff (⊥ : Ideal R) R :=
  ⟨fun x hx => by simpa [SModEq.bot] using hx 1⟩
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws.X1
theorem _root_.solution :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (Φ : Fr O Γ) (l : ℕ) [Fact l.Prime] {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] (a : O →+* Λ), Φ.Std l a → (∀ v, Φ.Mu v = ∅) → (∀ g ∈ Φ.N, a (Φ.ν g) = 1) → ∀ {Γb : Type} [Group Γb] [TopologicalSpace Γb] [IsTopologicalGroup Γb] [T2Space Γb] (π : Γ →* Γb), Φ.Quo π → ∀ c : PD Φ.ι Γ (ResidueField Λ), Φ.IsRes ((residue Λ).comp a) c → ∀ (R : Type) [CommRing R] [Algebra Λ R] [IsCO Λ R] (P : PD Φ.ι Γ R), Φ.IsDef a c P → ∀ (rb : Γb →* M4 (ResidueField Λ)) (hb : ∀ g, ∃ x, IsGSp x (rb g)), rb.comp π = c.r → Module.Finite (ResidueField Λ) (Fr.coneH2 (Φ.loc π) (adSp rb hb) fun v => bor (c.n v)) → ∃ m : ℕ, HasPres Λ R m (Module.finrank (ResidueField Λ) (Fr.coneH2 (Φ.loc π) (adSp rb hb) fun v => bor (c.n v))) ∧ Module.finrank (ResidueField Λ) (Fr.H1C (Φ.loc π) (adSp rb hb) fun v => bor (c.n v)) + 2 ≤ m + Module.finrank (ResidueField Λ) (Fr.coneH0 (adSp rb hb) fun v => bor (c.n v)) := by
  intro O Γ _ _ _ _ _ _ Φ l _ Λ _ _ _ _ _ a hS hMu hν Γb _ _ _ _ π hQ c hc R _ _ _ P hP rb hb hrb hfin
  have h2k : (2 : ResidueField Λ) ≠ 0 := hS.ok.two.ne_zero
  have h2 : IsUnit (2 : Λ) := by
    by_contra h
    exact h2k (by rw [← map_ofNat (residue Λ) 2]; exact (residue_eq_zero_iff _).2 h)

  obtain ⟨r, hr, hrc⟩ := (X1.descend Φ π hQ (maximalIdeal R)).1 P.r hP.1.pair.kill hP.1.cont
  have hνc : AdicCont (maximalIdeal Λ) fun g => (((Units.map a.toMonoidHom).comp Φ.ν g : Λˣ) : Λ) := by
    have := ap_mul (hS.cont 0) (hS.cont (Fin.rev 0))
    refine (congrArg _ (funext fun g => ?_)).mp this
    rw [← map_mul, ← Units.val_mul, hS.ok.mul]
    rfl
  obtain ⟨ν, hνe, hνc'⟩ := (X1.descend Φ π hQ (maximalIdeal Λ)).2 ((Units.map a.toMonoidHom).comp Φ.ν)
    (fun g hg => Units.ext (hν g hg)) hνc
  have hν' : ∀ g, (ν (π g) : Λ) = a (Φ.ν g) := fun g => congrArg Units.val (DFunLike.congr_fun hνe g)
  have hr' : ∀ g, r (π g) = P.r g := fun g => DFunLike.congr_fun hr g
  have hrb' : ∀ g, rb (π g) = c.r g := fun g => DFunLike.congr_fun hrb g
  haveI := ap_haus (ResidueField Λ)
  obtain ⟨rb', hrb2, hrbc⟩ := (X1.descend Φ π hQ (⊥ : Ideal (ResidueField Λ))).1 c.r hc.pair.kill hc.cont
  have hrr : rb' = rb := MonoidHom.ext fun g => by
    obtain ⟨g, rfl⟩ := hQ.onto g
    rw [hrb']
    exact DFunLike.congr_fun hrb2 g
  subst hrr
  have hWP : WP (Φ.loc π) (fun g => algebraMap Λ R (ν g)) r P.n := by
    refine ⟨fun g => ?_, fun v => (hP.1.pair.low v).1, fun v s => ?_⟩
    · obtain ⟨g, rfl⟩ := hQ.onto g
      rw [hν', hr']
      exact hP.1.pair.mult g
    · show IsUp (adj (P.n v) * r (π s) * P.n v)
      rw [hr']
      exact hP.1.pair.flag v s s.2
  have hob := X1.obWeak h2 (Φ.loc π) (fun v => hQ.cont.comp continuous_subtype_val) ν r P.n hνc' hWP hrc
    rb' c.n hb (fun g => by
      obtain ⟨g, rfl⟩ := hQ.onto g
      rw [hr', hrb', ← hP.1.red]
      rfl) (fun v => by rw [← hP.1.red]; rfl)
  obtain ⟨m, π₀, f, hπ₀, hker, hcard⟩ := obs_pres Λ R
    (Fr.coneH2 (Φ.loc π) (adSp rb' hb) fun v => bor (c.n v)) (fun A _ _ _ p hp hm κ _ ε hε hind => by
      obtain ⟨o, ho⟩ := hob A p hp hm κ ε hε hind
      refine ⟨o, fun d hd A' _ _ _ p' p'' η k1 k2 k3 k4 k5 => ?_⟩
      obtain ⟨q1, q2, q3⟩ := ho d hd A' p' p'' η k1 k2 k3 k4 k5
      exact X1.sect Φ l a hS hMu π hQ c hc R P hP ν r hν' hr A' p'' q1 q2 q3)
  refine ⟨m, ⟨π₀, f, hπ₀, hker⟩, ?_⟩
  obtain ⟨t, ht⟩ := X1.tanInj Φ l a hS hMu π hQ c hc R P hP rb' hb hrb
  have hq : 1 < Nat.card (ResidueField Λ) := Finite.one_lt_card
  haveI : Finite (R →ₐ[Λ] DualNumber (ResidueField Λ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  haveI hT := Finite.of_injective t ht
  have hle := Nat.card_le_card_of_injective t ht
  have hMF : Module.Finite (ResidueField Λ) (TanC (Φ.loc π) (adSp rb' hb) (fun v => bor (c.n v))
    (fun v => nil (c.n v)) (π Φ.g0) (tor (ResidueField Λ))) := Module.Finite.of_finite
  rw [hcard, Module.natCard_eq_pow_finrank (K := ResidueField Λ), Nat.pow_le_pow_iff_right hq] at hle
  obtain ⟨d1, d2⟩ := X1.spDims (ResidueField Λ) h2k
  obtain ⟨a1, a2⟩ := X1.adFacts rb' hb
  have hct := X1.coneTan (Φ.loc π) (adSp rb' hb) (fun v => bor (c.n v)) (fun v => nil (c.n v)) (π Φ.g0)
    (tor (ResidueField Λ)) (a1 fun i j => ap_lc (hrbc i j)).2
    (fun v s => a2 (c.n v) _ (hc.pair.low v).1
      (by
        show IsUp (adj (c.n v) * rb' (π s) * c.n v)
        rw [hrb']
        exact hc.pair.flag v s s.2)
      (by
        show IsUp (adj (c.n v) * rb' (π s)⁻¹ * c.n v)
        rw [← map_inv, hrb']
        exact hc.pair.flag v _ (inv_mem s.2)))
    (fun v => (d2 _ (hc.pair.low v).1).2) hMF
  rw [d1] at hct
  omega
end UpperTheory.V.Ws.X1
