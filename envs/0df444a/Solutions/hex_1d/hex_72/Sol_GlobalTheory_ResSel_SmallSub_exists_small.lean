-- Prove2me | solution 1 for GlobalTheory.ResSel.SmallSub.exists_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:11.193444+00:00
-- url     : https://prove2.me/submissions/e4e18928-b59d-4e83-864c-eb1f87a9c5a9

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Theorems.hex_85.hex_a8.Thm_GlobalTheory_ResSel_SmallSub_exists_fix_roots
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_ResSel_SmallSub_normal_of_comm
import Theorems.hex_52.hex_33.Thm_GlobalTheory_ResSel_SmallSub_l_ne_zero
import Theorems.hex_b7.hex_8c.Thm_GlobalTheory_ResSel_SmallSub_exists_eps
import Theorems.hex_02.hex_e5.Thm_GlobalTheory_ResSel_SmallSub_pD_not_mem
import Theorems.hex_5d.hex_99.Thm_GlobalTheory_ResSel_SmallSub_exists_kerT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_64.Thm_GlobalTheory_TwistDet_cConj_cConj
import Theorems.hex_c0.hex_75.Thm_GlobalTheory_TwistDet_cConj_mem_ine
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_TwistDet_exists_isConjPl
import Theorems.hex_88.hex_44.Thm_GlobalTheory_TwistDet_isOpen_comap_cConj
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_TwistDet_isPlaceOver_moveVal_cc
import Theorems.hex_7e.hex_28.Thm_GlobalTheory_TwistDet_mem_placesOver_conj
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.SmallSub
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N) (i : X.Tw)
namespace GlobalTheory.ResSel.SmallSub
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X)
    (i : X.Tw) (T : Set (X.Sig i)), (∀ s ∈ T, GalHyp bkP i s) → ∀ z, IsTameInertiaElementAtTwistPrime X i z → ∀ (M : ℕ) (H : Subgroup (GE N)),
    IsOpen (H : Set (GE N)) → H.Normal →
    (∀ v ∈ X.pD i, ∀ A : ValuationSubring N.Om, IsPlaceOver A v → Ine (F := D.host.E) A ≤ H) →
    ∃ L : Subgroup (GE N), IsOpen (L : Set (GE N)) ∧ L.Normal ∧ L ≤ H ∧ (∀ s ∈ T, Small i s L z) ∧
      (∀ g ∈ L, ∀ ζ : N.Om, ζ ^ (2 * X.l i ^ M) = 1 → g ζ = ζ) ∧ ∀ s ∈ T, ∀ g ∈ L, ∀ a b,
        (Tmat i s g - 1) a b ∈ Ideal.span {(X.l i : X.O0 i) ^ nu X i} * IsLocalRing.maximalIdeal (X.O0 i) := by
  intro D N X bkP i T hT z hz M H hH hN hI
  obtain ⟨K₁, o₁, c₁, f₁⟩ := exists_fix_roots (F := D.host.E) (Ω := N.Om) (n := 2 * X.l i ^ M)
    (mul_ne_zero two_ne_zero (pow_ne_zero _ (X.lPrime i).out.ne_zero))
  obtain ⟨K₂, o₂, c₂, f₂⟩ := exists_eps X i
  have hne : Ideal.span {(X.l i : X.O0 i) ^ nu X i} * IsLocalRing.maximalIdeal (X.O0 i) ≠ ⊥ :=
    mul_ne_zero (fun h => pow_ne_zero _ (l_ne_zero X i) (Ideal.span_singleton_eq_bot.1 h)) (IsDiscreteValuationRing.not_a_field _)
  choose K o n c f using fun s => exists_kerT X i s hne
  have := normal_of_comm c₁
  have := normal_of_comm c₂
  let H₀ : Subgroup (GE N) := H ⊓ (K₁ ⊓ (K₂ ⊓ ⨅ s : T, K s))
  have hK : (⨅ s : T, K s).Normal := Subgroup.normal_iInf_normal fun s => n s
  have hn₀ : H₀.Normal := inferInstance
  have ho₀ : IsOpen (H₀ : Set (GE N)) := by
    refine hH.inter (o₁.inter (o₂.inter ?_))
    change IsOpen ((⨅ s : T, K s : Subgroup (GE N)) : Set (GE N))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun s => o s
  have hw : ∀ v ∈ X.pD i, ∀ A : ValuationSubring N.Om, IsPlaceOver A v → ∀ w ∈ Ine (F := D.host.E) A,
      ∀ g, g * w * g⁻¹ * w⁻¹ ∈ H₀ := fun v hv A hA w hw g =>
    ⟨H.mul_mem (hN.conj_mem _ (hI v hv A hA hw) g) (H.inv_mem (hI v hv A hA hw)), c₁ _ _, c₂ _ _,
      Subgroup.mem_iInf.2 fun s => c s w ((hT s s.2).1.1 v (pD_not_mem X i hv).1 (pD_not_mem X i hv).2 A hA w hw) g⟩
  have hL : IsOpen ((H₀ ⊓ H₀.comap (cConj X) : Subgroup (GE N)) : Set (GE N)) := ho₀.inter (isOpen_comap_cConj X ho₀)
  have hf : ∀ s ∈ T, ∀ g ∈ H₀ ⊓ H₀.comap (cConj X), ∀ a b,
      (Tmat i s g - 1) a b ∈ Ideal.span {(X.l i : X.O0 i) ^ nu X i} * IsLocalRing.maximalIdeal (X.O0 i) :=
    fun s hs g hg => f s g (Subgroup.mem_iInf.1 hg.1.2.2.2 ⟨s, hs⟩)
  refine ⟨H₀ ⊓ H₀.comap (cConj X), hL, inferInstance, fun g hg => hg.1.1,
    fun s hs => ⟨hL, inferInstance, fun g g' hg => ?_, fun g => ?_, fun g hg => ⟨?_, f₂ g hg.1.2.2.1⟩⟩,
    fun g hg => f₁ g hg.1.2.1, hf⟩
  · obtain rfl : g' = cConj X g := AlgEquiv.ext hg
    simp only [Subgroup.mem_inf, Subgroup.mem_comap, cConj_cConj]
    exact and_comm
  · obtain ⟨v, hv, A, hA, hzA, -⟩ := hz
    refine ⟨hw v hv A hA z hzA g, ?_⟩
    obtain ⟨v', hv'⟩ := exists_isConjPl v
    have hv'' : v' ∈ X.pD i := by
      rw [← Finset.mem_coe, X.pD_eq] at hv ⊢
      exact mem_placesOver_conj hv' hv
    have := hw v' hv'' _ (isPlaceOver_moveVal_cc X hv' hA) _ (cConj_mem_ine X hzA) (cConj X g)
    change cConj X _ ∈ H₀
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv]
  · ext a b
    have h0 : (Tmat i s g - 1) a b ∈ IsLocalRing.maximalIdeal (X.O0 i) := Ideal.mul_le_right (hf s hs g hg a b)
    have := (IsLocalRing.residue_eq_zero_iff _).2 h0
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
end GlobalTheory.ResSel.SmallSub
