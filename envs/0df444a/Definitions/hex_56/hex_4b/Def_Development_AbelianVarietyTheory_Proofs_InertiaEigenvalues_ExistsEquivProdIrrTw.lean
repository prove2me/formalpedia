-- Prove2me | Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:52:41.109475+00:00
-- url     : https://prove2.me/theorems/564b8401-681f-5962-bc0b-fc5497369882
-- title:
--   Exists Equiv Prod Irr Tw
-- statement:
--   Definitions and structural lemmas for Exists Equiv Prod Irr Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivProdIrrTw.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_18.hex_30.Thm_Formalism_DivisionValues_Rb_tw_tw
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_56.hex_cb.Thm_GlobalTheory_SmGL_Segment_ext_first
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmGL_det_leviEmb
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_SmGL_det_parab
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
namespace GlobalTheory.LocGL
section General
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem IsSocle.twist {σ : Representation ℂ G W} {π : Representation ℂ G V} (h : IsSocle σ π) (χ : G →* ℂˣ) :
    IsSocle (SmGL.twist σ χ) (SmGL.twist π χ) := by
  obtain ⟨hi, f, hf, hS⟩ := h
  refine ⟨isIrreducible_twist hi χ, twistMap f χ, hf, fun S hS' => ?_⟩
  have hA : IsAtom (subrepTwist π χ S) := ((subrepTwist π χ).isAtom_iff S).2 hS'
  have hE := congrArg Subrepresentation.toSubmodule (hS _ hA)
  exact Subrepresentation.ext hE
theorem IsCosocle.twist {σ : Representation ℂ G W} {π : Representation ℂ G V} (h : IsCosocle σ π) (χ : G →* ℂˣ) :
    IsCosocle (SmGL.twist σ χ) (SmGL.twist π χ) := by
  obtain ⟨hi, f, hf, hS⟩ := h
  refine ⟨isIrreducible_twist hi χ, twistMap f χ, hf, fun S hS' => ?_⟩
  have hA : IsCoatom (subrepTwist π χ S) := ((subrepTwist π χ).isCoatom_iff S).2 hS'
  have hE := congrArg Subrepresentation.toSubmodule (hS _ hA)
  exact Subrepresentation.ext hE
theorem isSubquotient_twist {σ : Representation ℂ G W} {π : Representation ℂ G V} (h : IsSubquotient σ π)
    (χ : G →* ℂˣ) : IsSubquotient (twist σ χ) (twist π χ) := by
  obtain ⟨S, f, hf⟩ := h
  refine ⟨(subrepTwist π χ).symm S, ⟨f.toLinearMap, fun g => ?_⟩, hf⟩
  ext v
  have := f.isIntertwining _ _ g v
  change f ((χ g : ℂ) • (S.toRepresentation g v)) = (χ g : ℂ) • σ g (f v)
  rw [map_smul, this]
variable [TopologicalSpace G] [IsTopologicalGroup G]
def indTwistMap {P Q : Subgroup G} {σ : Representation ℂ P V} {τ : Representation ℂ Q W} (hQ : Q ≤ P)
    {χ : G →* ℂˣ} (hχ : IsSmoothChar χ) (L : V →ₗ[ℂ] W)
    (h : ∀ (q : Q) v, τ q (L v) = (χ q : ℂ) • L (σ ⟨q, hQ q.2⟩ v)) :
    smoothPart (ind P σ) →ₗ[ℂ] smoothPart (ind Q τ) where
  toFun f := ⟨⟨fun g => (χ g : ℂ) • L (f.1.1 g), fun q g => by
      have := f.1.2 ⟨q, hQ q.2⟩ g
      show (χ (q * g) : ℂ) • L (f.1.1 (q * g)) = τ q ((χ g : ℂ) • L (f.1.1 g))
      rw [map_smul, h, ← this, map_mul, Units.val_mul, smul_smul, mul_comm]⟩,
    mem_smoothPart_of_nhds (Filter.mem_of_superset
      ((IsOpen.inter f.2 hχ).mem_nhds (by simp)) fun g hg => by
        have h1 : ind P σ g f.1 = f.1 := hg.1
        have h2 : χ g = 1 := hg.2
        apply Subtype.ext
        funext x
        have : f.1.1 (x * g) = f.1.1 x := congrFun (congrArg Subtype.val h1) x
        show (χ (x * g) : ℂ) • L (f.1.1 (x * g)) = (χ x : ℂ) • L (f.1.1 x)
        rw [this, map_mul, h2, mul_one])⟩
  map_add' f g := Subtype.ext (Subtype.ext (funext fun x => by simp))
  map_smul' c f := Subtype.ext (Subtype.ext (funext fun x => by simp [smul_comm c]))
def smIndTwistEquiv {P Q : Subgroup G} {σ : Representation ℂ P V} {τ : Representation ℂ Q W} (hQ : Q ≤ P) (hP : P ≤ Q)
    {χ : G →* ℂˣ} (hχ : IsSmoothChar χ) (L : V ≃ₗ[ℂ] W)
    (h : ∀ (q : Q) v, τ q (L v) = (χ q : ℂ) • L (σ ⟨q, hQ q.2⟩ v)) :
    (twist (smInd P σ) χ).Equiv (smInd Q τ) :=
  .mk (LinearEquiv.ofLinear (indTwistMap hQ hχ L.toLinearMap h)
      (indTwistMap hP hχ.inv L.symm.toLinearMap fun p w => by
        obtain ⟨v, rfl⟩ := L.surjective w
        simp [h, smul_smul])
      (LinearMap.ext fun f => Subtype.ext (Subtype.ext (funext fun x => by
        simp [indTwistMap, smul_smul])))
      (LinearMap.ext fun f => Subtype.ext (Subtype.ext (funext fun x => by
        simp [indTwistMap, smul_smul]))))
    fun g => LinearMap.ext fun f => Subtype.ext (Subtype.ext (funext fun x => by
      show (χ x : ℂ) • L ((χ g : ℂ) • f.1.1 (x * g)) = (χ (x * g) : ℂ) • L (f.1.1 (x * g))
      rw [map_smul, smul_smul, map_mul, Units.val_mul]))
end General
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section Products
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n]
def parIndTwistEquiv (e : (Σ a, m a) ≃ n) (ρ : Representation ℂ (Levi k m) V) {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) :
    (twist (parInd e ρ) (detChar n χ)).Equiv (parInd e (twist ρ ((detChar n χ).comp (leviEmb k e)))) :=
  smIndTwistEquiv le_rfl le_rfl hχ.detChar (.refl ℂ V) fun q v => by
    show (deltaHalf k m (leviProj k e q) : ℂ) • (χ (GeneralLinearGroup.det (leviEmb k e (leviProj k e q))) : ℂ) •
        ρ (leviProj k e q) v = (χ (GeneralLinearGroup.det (q : GL n k)) : ℂ) •
          (deltaHalf k m (leviProj k e q) : ℂ) • ρ (leviProj k e q) v
    rw [det_leviEmb, det_parab, smul_comm]
def multiProdTwistEquiv (e : (Σ a, m a) ≃ n) {X : α → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (π : ∀ a, Representation ℂ (GL (m a) k) (X a)) {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) :
    (twist (multiProd e π) (detChar n χ)).Equiv (multiProd e fun a => twist (π a) (detChar (m a) χ)) :=
  (parIndTwistEquiv e (piTensor π) hχ).trans (parIndEquiv e (.mk (.refl ℂ _) fun g => by
    ext x
    simp [det_leviEmb, MultilinearMap.map_smul_univ]))
end Products
def prodIrrTwistEquiv {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    (twist (prodIrr x hd) (detChar (Fin N) χ)).Equiv (prodIrr (fun a => (x a).tw χ hχ) hd) :=
  (multiProdTwistEquiv _ _ hχ).trans (multiProdEquiv _ fun a => (x a).twEquiv χ hχ)
theorem exists_equiv_prodIrr_tw {h N : ℕ} {x y : Fin h → IrrGL k} (hd : ∑ a, (x a).1 = N) {χ : kˣ →* ℂˣ}
    {hχ : IsSmoothChar χ} (hy : ∀ a, y a = (x a).tw χ hχ) :
    ∃ hd' : ∑ a, (y a).1 = N, Nonempty ((twist (prodIrr x hd) (detChar (Fin N) χ)).Equiv (prodIrr y hd')) := by
  obtain rfl : y = fun a => (x a).tw χ hχ := funext hy
  exact ⟨hd, ⟨prodIrrTwistEquiv x hd χ hχ⟩⟩
theorem HasSupport.tw {n : Type} [Fintype n] [DecidableEq n] {π : Representation ℂ (GL n k) V}
    {s : Multiset (IrrGL k)} (h : HasSupport π s) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    HasSupport (twist π (detChar n χ)) (s.map (·.tw χ hχ)) := by
  obtain ⟨h', x, hx, hi, hc, e, hsq⟩ := h
  refine ⟨h', fun a => (x a).tw χ hχ, ?_, isIrreducible_twist hi _, fun a => ?_, e, ?_⟩
  · rw [← hx, Multiset.map_map]; rfl
  · have hcu : (x a).IsCusp := ⟨(hc a).1, (hc a).2.2⟩
    exact ⟨(hcu.tw χ hχ).1, ((x a).tw χ hχ).2.rep.irr, (hcu.tw χ hχ).2⟩
  · have E := (multiProdTwistEquiv e (fun a => (x a).rep) hχ).trans
      (multiProdEquiv e fun a => (x a).twEquiv χ hχ)
    exact (isSubquotient_twist hsq _).trans (IsSubquotient.of_injective E.toIntertwiningMap
      E.toLinearEquiv.injective)
theorem IrrGL.tw_nu (x : IrrGL k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) (s : ℂ) :
    (x.tw χ hχ).nu s = (x.nu s).tw χ hχ := by
  unfold nu
  rw [tw_tw, tw_tw]
  congr 1
  exact mul_comm _ _
theorem IrrGL.tw_tw_inv (x : IrrGL k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : (x.tw χ hχ).tw χ⁻¹ hχ.inv = x := by
  have key : ∀ (ψ : kˣ →* ℂˣ) (hψ : IsSmoothChar ψ), ψ = 1 → x.tw ψ hψ = x := by
    rintro ψ hψ rfl
    exact tw_one x hψ
  rw [tw_tw]
  exact key _ _ (mul_inv_cancel χ)
theorem IrrGL.tw_injective (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    Function.Injective fun x : IrrGL k => x.tw χ hχ := by
  intro x y h
  have h' : x.tw χ hχ = y.tw χ hχ := h
  rw [← tw_tw_inv x χ hχ, h', tw_tw_inv]
theorem segment_tw_first (Δ : Segment k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    (Δ.tw χ hχ).first = Δ.first.tw χ hχ :=
  Segment.first_ofFirst _ _ _ _
end GlobalTheory.LocGL
namespace GlobalTheory.SmGL.Segment
open GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem term_tw (Δ : Segment k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) (a : Fin Δ.len) :
    (Δ.tw χ hχ).term a = (Δ.term a).tw χ hχ := by
  unfold term
  rw [segment_tw_first]
  exact IrrGL.tw_nu _ _ _ _
theorem carrier_tw (Δ : Segment k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    (Δ.tw χ hχ).carrier = (fun x => x.tw χ hχ) '' Δ.carrier := by
  unfold carrier
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun a => term_tw Δ χ hχ a)
theorem tw_tw_inv (Δ : Segment k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : (Δ.tw χ hχ).tw χ⁻¹ hχ.inv = Δ := by
  apply ext_first
  · rw [segment_tw_first, segment_tw_first, IrrGL.tw_tw_inv]
  · rfl
theorem Linked.tw {Δ Δ' : Segment k} (h : Linked Δ Δ') (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    Linked (Δ.tw χ hχ) (Δ'.tw χ hχ) := by
  obtain ⟨⟨Γ, hΓ⟩, h1, h2⟩ := h
  have hinj := IrrGL.tw_injective χ hχ
  refine ⟨⟨Γ.tw χ hχ, ?_⟩, ?_, ?_⟩
  · rw [carrier_tw, carrier_tw, carrier_tw, hΓ, Set.image_union]
  · rwa [carrier_tw, carrier_tw, Set.image_subset_image_iff hinj]
  · rwa [carrier_tw, carrier_tw, Set.image_subset_image_iff hinj]
theorem Precedes.tw {Δ Δ' : Segment k} (h : Precedes Δ Δ') (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    Precedes (Δ.tw χ hχ) (Δ'.tw χ hχ) := by
  obtain ⟨hl, j, hj, he⟩ := h
  refine ⟨hl.tw χ hχ, j, hj, ?_⟩
  rw [segment_tw_first, segment_tw_first, he, IrrGL.tw_nu]
theorem precedes_tw_iff {Δ Δ' : Segment k} (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    Precedes (Δ.tw χ hχ) (Δ'.tw χ hχ) ↔ Precedes Δ Δ' := by
  refine ⟨fun h => ?_, fun h => h.tw χ hχ⟩
  have := h.tw χ⁻¹ hχ.inv
  rwa [tw_tw_inv, tw_tw_inv] at this
end GlobalTheory.SmGL.Segment
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
section Classifications
variable {π : Representation ℂ (GL (Fin N) k) V} {Δ : Segment k} {𝔪 : Multiset (Segment k)}
theorem IsZSeg.tw (h : IsZSeg Δ π) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    IsZSeg (Δ.tw χ hχ) (twist π (detChar (Fin N) χ)) := by
  obtain ⟨hd, hs⟩ := h
  obtain ⟨hd', ⟨E⟩⟩ := exists_equiv_prodIrr_tw (y := (Δ.tw χ hχ).term) hd (hχ := hχ)
    (fun a => Segment.term_tw Δ χ hχ a)
  exact ⟨hd', (hs.twist _).of_equiv (.refl _) E⟩
theorem IsLSeg.tw (h : IsLSeg Δ π) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    IsLSeg (Δ.tw χ hχ) (twist π (detChar (Fin N) χ)) := by
  obtain ⟨hd, hs⟩ := h
  obtain ⟨hd', ⟨E⟩⟩ := exists_equiv_prodIrr_tw (y := (Δ.tw χ hχ).term) hd (hχ := hχ)
    (fun a => Segment.term_tw Δ χ hχ a)
  exact ⟨hd', (hs.twist _).of_equiv (.refl _) E⟩
theorem IsOrderedForm.tw {h : ℕ} {Δ : Fin h → Segment k} (H : IsOrderedForm Δ 𝔪) (χ : kˣ →* ℂˣ)
    (hχ : IsSmoothChar χ) : IsOrderedForm (fun i => (Δ i).tw χ hχ) (𝔪.map (·.tw χ hχ)) := by
  obtain ⟨hm, hp⟩ := H
  refine ⟨?_, fun i j hij => ?_⟩
  · rw [← hm, Multiset.map_map]; rfl
  · rw [Segment.precedes_tw_iff]; exact hp i j hij
theorem ZFactors.tw {h : ℕ} {x : Fin h → IrrGL k} (H : ZFactors 𝔪 x) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    ZFactors (𝔪.map (·.tw χ hχ)) fun a => (x a).tw χ hχ := by
  obtain ⟨Δ, hΔ, hz⟩ := H
  exact ⟨fun i => (Δ i).tw χ hχ, hΔ.tw χ hχ, fun i => ((hz i).tw χ hχ).of_equiv ((x i).twEquiv χ hχ)⟩
theorem LFactors.tw {h : ℕ} {x : Fin h → IrrGL k} (H : LFactors 𝔪 x) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    LFactors (𝔪.map (·.tw χ hχ)) fun a => (x a).tw χ hχ := by
  obtain ⟨Δ, hΔ, hz⟩ := H
  exact ⟨fun i => (Δ i).tw χ hχ, hΔ.tw χ hχ, fun i => ((hz i).tw χ hχ).of_equiv ((x i).twEquiv χ hχ)⟩
theorem IsZ.tw (h : IsZ 𝔪 π) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    IsZ (𝔪.map (·.tw χ hχ)) (twist π (detChar (Fin N) χ)) := by
  obtain ⟨h', x, hd, hz, hs⟩ := h
  exact ⟨h', fun a => (x a).tw χ hχ, hd, hz.tw χ hχ,
    (hs.twist _).of_equiv (.refl _) (prodIrrTwistEquiv x hd χ hχ)⟩
theorem IsL.tw (h : IsL 𝔪 π) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    IsL (𝔪.map (·.tw χ hχ)) (twist π (detChar (Fin N) χ)) := by
  obtain ⟨h', x, hd, hz, hs⟩ := h
  exact ⟨h', fun a => (x a).tw χ hχ, hd, hz.tw χ hχ,
    (hs.twist _).of_equiv (.refl _) (prodIrrTwistEquiv x hd χ hχ)⟩
end Classifications
def prod₂Equiv {r t : ℕ} {V' W' : Type} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    {π₁ : Representation ℂ (GL (Fin r) k) V} {π₂ : Representation ℂ (GL (Fin t) k) W}
    {σ₁ : Representation ℂ (GL (Fin r) k) V'} {σ₂ : Representation ℂ (GL (Fin t) k) W'}
    (φ₁ : π₁.Equiv σ₁) (φ₂ : π₂.Equiv σ₂) : (prod₂ π₁ π₂).Equiv (prod₂ σ₁ σ₂) :=
  parIndEquiv _ (compEquiv (ρ := extTensor π₁ π₂) (σ := extTensor σ₁ σ₂)
    (.mk (TensorProduct.congr φ₁.toLinearEquiv φ₂.toLinearEquiv) fun g => by
      ext v w
      exact congrArg₂ (fun a b => a ⊗ₜ[ℂ] b) (φ₁.toIntertwiningMap.isIntertwining _ _ g.1 v)
        (φ₂.toIntertwiningMap.isIntertwining _ _ g.2 w)) _)
end GlobalTheory.LocGL


