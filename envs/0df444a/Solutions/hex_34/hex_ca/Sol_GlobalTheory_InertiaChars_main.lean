-- Prove2me | solution 1 for GlobalTheory.InertiaChars.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:54:18.801019+00:00
-- url     : https://prove2.me/submissions/b1f5f0fd-db40-43ae-9e0e-755900312d4b

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_ad.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfPolyPow
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InerDecomp
import Definitions.hex_f7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootsOfUnityCharacterHom
import Definitions.hex_97.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExtendCharacterTrivialOnNormal
import Definitions.hex_05.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfPoly
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
import Definitions.hex_43.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqOfMemDpcris
import Theorems.hex_e2.hex_c5.Thm_GlobalTheory_InertiaChars_IK_le_iner
import Theorems.hex_df.hex_4f.Thm_GlobalTheory_InertiaChars_coprime_orderOf
import Theorems.hex_e3.hex_5d.Thm_GlobalTheory_InertiaChars_exists_gen
import Theorems.hex_6c.hex_84.Thm_GlobalTheory_InertiaChars_aeval_actVB
import Theorems.hex_00.hex_0f.Thm_GlobalTheory_InertiaChars_aeval_eq_of_mem_Dpcris
import Theorems.hex_e0.hex_0e.Thm_GlobalTheory_InertiaChars_prod_dvd_pow
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c0.hex_74.Thm_GlobalTheory_BKReal_exists_gen
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_92.hex_4a.Thm_GlobalTheory_InertiaDecomp_iner_decomp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_87.hex_86.Thm_GlobalTheory_PassPolyPow_main
import Theorems.hex_9f.hex_c4.Thm_GlobalTheory_PassPoly_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_83.hex_44.Thm_GlobalTheory_Per_ExactMult_map_mul
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_3e.hex_30.Thm_GlobalTheory_TameInertiaCyclic_exists_gen
import Theorems.hex_d7.hex_85.Thm_GlobalTheory_UnramIdem_exists_gen
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_1f.hex_13.Thm_GlobalTheory_exists_rootsOfUnity_character_hom
import Theorems.hex_5c.hex_1a.Thm_GlobalTheory_extend_characters_and_generator
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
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
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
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
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.NG.epsMap_apply
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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



set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
noncomputable section
open GlobalTheory GlobalTheory.InertiaChars
open TensorProduct
set_option maxHeartbeats 4000000
open Classical
namespace GlobalTheory.InertiaChars
set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.solution : ∀ (D : D7) (P : Pend D), TieInePoly D → InertEq D → ∀ (i : D.nd.Loc) (k : Fin 2), D.nd.l i = D.host.g k →
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (Y : Finset (Fb (D.host.g k) (D.host.g_prime k))), (∀ y ∈ Y, y ≠ 0 ∧ y ^ D.what₂.restRowsFiniteGroupCard = 1) →
  ∀ (K' : FinExt (D.nd.l i)) (h : (D.nbr i w hw).Kw.1 ≤ K'.1) (hN : (GKin h).Normal) (hF : (GKin h).FiniteIndex)
    (hS : ∀ (g : ↥(GK (D.nbr i w hw).Kw)) (c : ↥(K0 K')), ∃ c' : ↥(K0 K'),
      ((D.loc (D.nd.l i)).PD (D.nbr i w hw).Kw).actB g (algebraMap ↥(K0 K') (D.loc (D.nd.l i)).R.B c) =
        algebraMap ↥(K0 K') (D.loc (D.nd.l i)).R.B c'),
  (∀ y ∈ Y, ∀ g ∈ GKin h,
      (((D.nbr i w hw).e.symm g : Gw D.nd w) : GE D.nd) ∈ Ine (F := D.host.E) (D.nd.plOm.1 w) →
        P.om k w y (((D.nbr i w hw).e.symm g : Gw D.nd w) : GE D.nd) = 1) →
  ∃ ch : Fb (D.host.g k) (D.host.g_prime k) → ((pc (D.loc (D.nd.l i)) h hN hF hS).Iner →* (Br.LL D.nbr i w hw)ˣ),
    ∀ S : Finset (Fb (D.host.g k) (D.host.g_prime k)), S ⊆ Y → ∀ (m : ℕ) (R : GE D.nd →* GL (Fin m) (D.nd.O i)),
      Continuous (fun g => ((R g : GL (Fin m) (D.nd.O i)) : Matrix (Fin m) (Fin m) (D.nd.O i))) →
      (pc (D.loc (D.nd.l i)) h hN hF hS).IsPotCrys ((D.nbr i w hw).rep (R.comp (decS D.nd w))) →
      ∀ M : Multiset (Fb (D.host.g k) (D.host.g_prime k)), (∀ y ∈ M, y ∈ S) →
      (∀ σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 w),
        D.naut.inePol (D.naut.wdOf i (mapRep (iotaOQ D.nd D.naut i) R) w) σ =
          (M.map fun y => X - C (P.om k w y σ)).prod) →
      (pc (D.loc (D.nd.l i)) h hN hF hS).InertiaThrough ((D.nbr i w hw).rep (R.comp (decS D.nd w))) (S.image ch) := by
  intro D P hTie hIE i k hik w hw Y hY K' h hN hF hS hH
  have hn : 0 < D.what₂.restRowsFiniteGroupCard := D.what₂.restRowsFiniteGroupCard_pos
  haveI : NeZero D.what₂.restRowsFiniteGroupCard := ⟨hn.ne'⟩
  have hιinj : Function.Injective (iotaO D.nd D.naut i) :=
    (((D.naut.iotaQC i).toRingHom.comp (D.naut.iotaQ i)).injective).comp
      (IsFractionRing.injective (D.nd.O i) (FractionRing (D.nd.O i)))
  obtain ⟨ζ, hζ⟩ := P.zetaPrimitiveRoot i

  let ιg : ↥(GK (D.nbr i w hw).Kw) →* GE D.nd := (decS D.nd w).comp (D.nbr i w hw).e.symm.toMonoidHom
  have hιg : ∀ s, ιg s = (((D.nbr i w hw).e.symm s : Gw D.nd w) : GE D.nd) := fun s => rfl
  have hIne : ∀ s ∈ IK (D.nbr i w hw).Kw, ιg s ∈ Ine (F := D.host.E) (D.nd.plOm.1 w) := by
    intro s hs
    rw [← hIE i w hw] at hs
    exact hs
  obtain ⟨Ψ, hΨ⟩ := GlobalTheory.exists_rootsOfUnity_character_hom (Γ := ↥(IK (D.nbr i w hw).Kw)) (F := Fb (D.host.g k) (D.host.g_prime k))
    (LL := ↥(D.nbr i w hw).LL.1) D.what₂.restRowsFiniteGroupCard hn (fun x s => P.om k w x (ιg s))
    (fun x hx => by simpa using P.om_one k w x hx)
    (fun x hx s s' => by
      simpa using P.om_mul k w x hx _ (hIne s s.2) _ (hIne s' s'.2))
    (fun x y hx hy s => P.tameInertiaChar_mul_root k w x y hx hy _ (hIne s s.2))
    (iotaO D.nd D.naut i) hιinj ζ hζ (D.nbr i w hw).toLL

  have hdec : ∀ g ∈ (pc (D.loc (D.nd.l i)) h hN hF hS).Iner, ∃ s ∈ IK (D.nbr i w hw).Kw, s⁻¹ * g ∈ GKin h :=
    fun g hg => GlobalTheory.InertiaDecomp.iner_decomp _ (D.loc (D.nd.l i)) _ K' h hN hF hS g hg
  have hYu : ∀ y ∈ (Y : Set (Fb (D.host.g k) (D.host.g_prime k))),
      ∃ u : ↥(rootsOfUnity D.what₂.restRowsFiniteGroupCard (Fb (D.host.g k) (D.host.g_prime k))),
        ((u : (Fb (D.host.g k) (D.host.g_prime k))ˣ) : Fb (D.host.g k) (D.host.g_prime k)) = y := by
    intro y hy
    obtain ⟨hy0, hyn⟩ := hY y hy
    refine ⟨⟨Units.mk0 y hy0, ?_⟩, rfl⟩
    rw [mem_rootsOfUnity]; exact Units.ext (by simpa using hyn)
  have hYH : ∀ u : ↥(rootsOfUnity D.what₂.restRowsFiniteGroupCard (Fb (D.host.g k) (D.host.g_prime k))),
      ((u : (Fb (D.host.g k) (D.host.g_prime k))ˣ) : Fb (D.host.g k) (D.host.g_prime k)) ∈
        (Y : Set (Fb (D.host.g k) (D.host.g_prime k))) →
      ∀ s : ↥(IK (D.nbr i w hw).Kw), (s : ↥(GK (D.nbr i w hw).Kw)) ∈ GKin h → Ψ u s = 1 := by
    intro u hu s hs
    obtain ⟨o, ho, ho'⟩ := hΨ u s
    have h1 : P.om k w ((u : (Fb (D.host.g k) (D.host.g_prime k))ˣ) : Fb (D.host.g k) (D.host.g_prime k)) (ιg s) = 1 :=
      hH _ hu s hs (hIne s s.2)
    have h2 : o = 1 := hιinj (by rw [ho, map_one]; exact h1)
    exact Units.ext (by rw [ho', h2, map_one]; rfl)
  have X8 := GlobalTheory.extend_characters_and_generator (G := ↥(GK (D.nbr i w hw).Kw)) (F := Fb (D.host.g k) (D.host.g_prime k)) (LL := ↥(D.nbr i w hw).LL.1) (pc (D.loc (D.nd.l i)) h hN hF hS).Iner (IK (D.nbr i w hw).Kw) (GKin h) hN (IK_le_iner _ (D.loc (D.nd.l i)) _ K' h hN hF hS) hdec D.what₂.restRowsFiniteGroupCard hn Ψ (Y : Set (Fb (D.host.g k) (D.host.g_prime k))) hYu hYH
  obtain ⟨ch, hch, c, hc, hck⟩ := X8
  refine ⟨ch, fun S hSY m R hcont hpot M hMS hPol => ?_⟩
  have hSu : ∀ y ∈ S, ∃ u : ↥(rootsOfUnity D.what₂.restRowsFiniteGroupCard (Fb (D.host.g k) (D.host.g_prime k))),
      ((u : (Fb (D.host.g k) (D.host.g_prime k))ˣ) : Fb (D.host.g k) (D.host.g_prime k)) = y ∧
      ((u : (Fb (D.host.g k) (D.host.g_prime k))ˣ) : Fb (D.host.g k) (D.host.g_prime k)) ∈
        (Y : Set (Fb (D.host.g k) (D.host.g_prime k))) := by
    intro y hy
    obtain ⟨u, hu⟩ := hYu y (hSY hy)
    exact ⟨u, hu, hu ▸ hSY hy⟩

  have G1 : ∀ a ∈ S.image ch, ∀ g : (pc (D.loc (D.nd.l i)) h hN hF hS).Iner,
      (g : ↥(GK (D.nbr i w hw).Kw)) ∈ (pc (D.loc (D.nd.l i)) h hN hF hS).H → a g = 1 := by
    intro a ha g hg
    refine Exists.elim (Finset.mem_image.1 ha) fun y hy => ?_
    refine Exists.elim (hSu y hy.1) fun u hu => ?_
    rw [← hy.2, ← hu.1, hch u hu.2 g 1 (IK (D.nbr i w hw).Kw).one_mem (by rw [inv_one, one_mul]; exact hg)]
    exact map_one (Ψ u)
  have G2 : ∀ a ∈ S.image ch, Nat.Coprime (orderOf a) (D.nd.l i) := by
    intro a ha
    refine Exists.elim (Finset.mem_image.1 ha) fun y hy => ?_
    refine Exists.elim (hSu y hy.1) fun u hu => ?_
    have hu1 : u ^ orderOf (u : (Fb (D.host.g k) (D.host.g_prime k))ˣ) = 1 :=
      Subtype.ext (by rw [SubmonoidClass.coe_pow, pow_orderOf_eq_one]; rfl)
    have hpow : a ^ orderOf (u : (Fb (D.host.g k) (D.host.g_prime k))ˣ) = 1 := by
      ext g
      refine Exists.elim (hdec g g.2) fun s hs => ?_
      rw [MonoidHom.pow_apply, ← hy.2, ← hu.1, hch u hu.2 g s hs.1 hs.2, ← MonoidHom.pow_apply, ← map_pow, hu1,
        map_one]
      rfl
    have hchar : CharP (Fb (D.host.g k) (D.host.g_prime k)) (D.host.g k) := by
      haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      infer_instance
    have hcop := @coprime_orderOf (D.host.g k) ⟨D.host.g_prime k⟩ _ _ hchar
      (u : (Fb (D.host.g k) (D.host.g_prime k))ˣ) D.what₂.restRowsFiniteGroupCard hn ((mem_rootsOfUnity _ _).1 u.2)
    have hc2 := Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hpow) hcop
    rwa [← hik] at hc2

  have G4 := exists_gen (G := ↥(GK (D.nbr i w hw).Kw)) (F := ↥(D.nbr i w hw).LL.1) (pc (D.loc (D.nd.l i)) h hN hF hS).Iner c D.what₂.restRowsFiniteGroupCard hn hc (S.image ch) (fun a ha => by
    refine Exists.elim (Finset.mem_image.1 ha) fun y hy => ?_
    rw [← hy.2]
    exact hck y (hSY hy.1))
  have G3 : ∀ g : (pc (D.loc (D.nd.l i)) h hN hF hS).Iner, ∃ m' : ℕ,
      ∀ d ∈ (pc (D.loc (D.nd.l i)) h hN hF hS).Dpcris ((D.nbr i w hw).rep (R.comp (decS D.nd w))),
        (aeval (actVB ((D.loc (D.nd.l i)).PD (D.nbr i w hw).Kw) ((D.nbr i w hw).rep (R.comp (decS D.nd w)))
          (g : ↥(GK (D.nbr i w hw).Kw)))
          ((∏ a ∈ S.image ch, (X - C ((a g : (↥(D.nbr i w hw).LL.1)ˣ) : ↥(D.nbr i w hw).LL.1))) ^ m')) d = 0 := by
    intro g
    refine ⟨Multiset.card M, fun d hd => ?_⟩
    refine Exists.elim (hdec g g.2) fun s hs => ?_
    have hσ := hIne s hs.1
    have hO : ∀ y ∈ M, ∃ o : D.nd.O i, iotaO D.nd D.naut i o = P.om k w y (ιg s) ∧
        ((ch y g : (↥(D.nbr i w hw).LL.1)ˣ) : ↥(D.nbr i w hw).LL.1) = (D.nbr i w hw).toLL o := by
      intro y hy
      refine Exists.elim (hSu y (hMS y hy)) fun u hu => ?_
      refine Exists.elim (hΨ u ⟨s, hs.1⟩) fun o ho => ?_
      refine ⟨o, by rw [ho.1, hu.1], ?_⟩
      rw [← hu.1, hch u hu.2 g s hs.1 hs.2, ho.2]
    choose! o ho using hO
    have hpmap : ((M.map fun y => X - C (o y)).prod).map (iotaO D.nd D.naut i) =
        D.naut.inePol (D.naut.wdOf i (mapRep (iotaOQ D.nd D.naut i) R) w) (ιg s) := by
      rw [hPol _ hσ, Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun y hy => ?_
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, (ho y hy).1]
    have hT := hTie i w hw K' h hN hF hS m R hcont hpot ((D.nbr i w hw).e.symm s) hσ _ hpmap d hd
    have hq : ((M.map fun y => X - C (o y)).prod).map (D.nbr i w hw).toLL =
        (M.map fun y => X - C ((ch y g : (↥(D.nbr i w hw).LL.1)ˣ) : ↥(D.nbr i w hw).LL.1)).prod := by
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun y hy => ?_
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, (ho y hy).2]
    have hkill : (aeval (actVB (pc (D.loc (D.nd.l i)) h hN hF hS).PD ((D.nbr i w hw).rep (R.comp (decS D.nd w))) s)
        (((M.map fun y => X - C (o y)).prod).map (D.nbr i w hw).toLL)) d = 0 := by
      rw [aeval_actVB _ _ s _ (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
      refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) hT
      rw [Polynomial.coeff_map, map_pow, MulEquiv.apply_symm_apply]
      try rfl
    obtain ⟨r, hr⟩ := prod_dvd_pow M (S.image ch) (fun y => ((ch y g : (↥(D.nbr i w hw).LL.1)ˣ) : ↥(D.nbr i w hw).LL.1))
      (fun a => ((a g : (↥(D.nbr i w hw).LL.1)ˣ) : ↥(D.nbr i w hw).LL.1))
      (fun y hy => ⟨ch y, Finset.mem_image_of_mem ch (hMS y hy), rfl⟩)
    refine (aeval_eq_of_mem_Dpcris (pc (D.loc (D.nd.l i)) h hN hF hS) _ _ s hs.2 _ d hd).trans ?_
    rw [hr, mul_comm, map_mul, Module.End.mul_apply, ← hq, hkill, map_zero]
  exact GlobalTheory.PassPolyPow.main (D.nd.l i) (D.loc (D.nd.l i)) (D.nbr i w hw).Kw K' (D.nbr i w hw).LL h hN hF hS _ _
    (S.image ch) G1 G2 G3 G4
end GlobalTheory.InertiaChars
