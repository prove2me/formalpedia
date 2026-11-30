-- Prove2me | Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:42:37.168052+00:00
-- url     : https://prove2.me/theorems/4e9be366-aed9-50e6-9f08-a81771832d51
-- title:
--   Nonempty Equiv Of Range Eq
-- statement:
--   Definitions and structural lemmas for Nonempty Equiv Of Range Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivOfRangeEq.lean

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4c.hex_45.Thm_GlobalTheory_SmGL_Model_jhMult_ofChar_ne
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_SmGL_jhMult_congr_left
import Theorems.hex_9f.hex_07.Thm_GlobalTheory_SmGL_jhMult_self
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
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
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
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
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
section General
variable {G H M V W X : Type} [Group G] [Group H] [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
def descend (ρ : Representation ℂ G V) (q : G →* M) (hq : Function.Surjective q) (h : ∀ g, q g = 1 → ρ g = 1) :
    Representation ℂ M V :=
  (Units.coeHom _).comp (q.liftOfSurjective hq ⟨ρ.toHomUnits, fun g hg => Units.ext (h g hg)⟩)
@[simp] theorem descend_apply (ρ : Representation ℂ G V) (q : G →* M) (hq : Function.Surjective q)
    (h : ∀ g, q g = 1 → ρ g = 1) (g : G) : descend ρ q hq h (q g) = ρ g := by
  simp [descend]
def equivOfBijective {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (f : ρ.IntertwiningMap σ)
    (hf : Function.Bijective f) : ρ.Equiv σ :=
  .mk (LinearEquiv.ofBijective f.toLinearMap hf) f.isIntertwining'
def twistEquiv {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) (χ : G →* ℂˣ) :
    (twist ρ χ).Equiv (twist σ χ) :=
  equivOfBijective (twistMap e.toIntertwiningMap χ) e.toLinearEquiv.bijective
def compEquiv {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) (s : H →* G) :
    Representation.Equiv (ρ.comp s) (σ.comp s) :=
  equivOfBijective (compMap e.toIntertwiningMap s) e.toLinearEquiv.bijective
def piTensorEquiv {α : Type} {Γ Y Z : α → Type} [∀ a, Group (Γ a)] [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)]
    [∀ a, AddCommGroup (Z a)] [∀ a, Module ℂ (Z a)] {ρ : ∀ a, Representation ℂ (Γ a) (Y a)}
    {σ : ∀ a, Representation ℂ (Γ a) (Z a)} (e : ∀ a, (ρ a).Equiv (σ a)) : (piTensor ρ).Equiv (piTensor σ) :=
  .mk (PiTensorProduct.congr fun a => (e a).toLinearEquiv) fun g => by
    ext x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, piTensor_tprod, LinearEquiv.coe_coe,
      PiTensorProduct.congr_tprod]
    congr 1
    funext a
    exact (e a).toIntertwiningMap.isIntertwining _ _ _ _
def subrepIso {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    Subrepresentation ρ ≃o Subrepresentation σ where
  toFun S := ⟨S.toSubmodule.comap e.symm.toLinearMap, fun g v hv => by
    show e.symm.toIntertwiningMap (σ g v) ∈ S.toSubmodule
    rw [e.symm.toIntertwiningMap.isIntertwining]
    exact S.apply_mem_toSubmodule g hv⟩
  invFun S := ⟨S.toSubmodule.comap e.toLinearMap, fun g v hv => by
    show e.toIntertwiningMap (ρ g v) ∈ S.toSubmodule
    rw [e.toIntertwiningMap.isIntertwining]
    exact S.apply_mem_toSubmodule g hv⟩
  left_inv S := by
    ext v
    show e.symm (e v) ∈ S.toSubmodule ↔ _
    simp
  right_inv S := by
    ext v
    show e (e.symm v) ∈ S.toSubmodule ↔ _
    simp
  map_rel_iff' := by
    intro S T
    refine ⟨fun h v hv => ?_, fun h v hv => h hv⟩
    have h1 : e.symm (e v) ∈ S.toSubmodule := by rw [e.symm_apply_apply]; exact hv
    have h2 : e.symm (e v) ∈ T.toSubmodule := h h1
    rwa [e.symm_apply_apply] at h2
def subrepTwist (ρ : Representation ℂ G V) (χ : G →* ℂˣ) : Subrepresentation (twist ρ χ) ≃o Subrepresentation ρ where
  toFun S := ⟨S.toSubmodule, fun g v hv => by
    have := S.toSubmodule.smul_mem (((χ g)⁻¹ : ℂˣ) : ℂ) (S.apply_mem_toSubmodule g hv)
    simpa [smul_smul] using this⟩
  invFun S := ⟨S.toSubmodule, fun g v hv => S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule g hv)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl
theorem isIrreducible_twist {ρ : Representation ℂ G V} (h : ρ.IsIrreducible) (χ : G →* ℂˣ) :
    (twist ρ χ).IsIrreducible := (subrepTwist ρ χ).isSimpleOrder_iff.2 h
def IsSocle (σ : Representation ℂ G W) (π : Representation ℂ G V) : Prop :=
  σ.IsIrreducible ∧ ∃ f : σ.IntertwiningMap π, Function.Injective f ∧
    ∀ S : Subrepresentation π, IsAtom S → S = f.range
def IsCosocle (σ : Representation ℂ G W) (π : Representation ℂ G V) : Prop :=
  σ.IsIrreducible ∧ ∃ f : π.IntertwiningMap σ, Function.Surjective f ∧
    ∀ S : Subrepresentation π, IsCoatom S → S = f.ker
theorem isAtom_range {σ : Representation ℂ G W} {π : Representation ℂ G V} (h : σ.IsIrreducible)
    (f : σ.IntertwiningMap π) (hf : Function.Injective f) : IsAtom f.range := by
  have := Model.nontrivial_of_isIrreducible h
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  refine ⟨fun e => hw (hf ?_), fun S hS => ?_⟩
  · have : f w ∈ (⊥ : Subrepresentation π) := e ▸ ⟨w, rfl⟩
    rw [map_zero]; exact this
  · let T : Subrepresentation σ := ⟨S.toSubmodule.comap f.toLinearMap, fun g v hv => by
      show f (σ g v) ∈ S.toSubmodule
      rw [f.isIntertwining]
      exact S.apply_mem_toSubmodule g hv⟩
    rcases eq_bot_or_eq_top T with e | e
    · refine eq_bot_iff.2 fun v hv => ?_
      obtain ⟨x, rfl⟩ := hS.le hv
      have hx : x ∈ T := hv
      rw [e] at hx
      have hx' : x = 0 := hx
      show f x = 0
      rw [hx', map_zero]
    · refine absurd (fun v hv => ?_) hS.not_ge
      obtain ⟨x, rfl⟩ := hv
      have hx : x ∈ T := e ▸ trivial
      exact hx
theorem nonempty_equiv_of_range_eq {σ : Representation ℂ G W} {τ : Representation ℂ G X} {π : Representation ℂ G V}
    (f : σ.IntertwiningMap π) (hf : Function.Injective f) (g : τ.IntertwiningMap π) (hg : Function.Injective g)
    (h : f.range = g.range) : Nonempty (σ.Equiv τ) := by
  let e : W ≃ₗ[ℂ] X := (LinearEquiv.ofInjective f.toLinearMap hf).trans
    ((LinearEquiv.ofEq _ _ (congrArg Subrepresentation.toSubmodule h)).trans
      (LinearEquiv.ofInjective g.toLinearMap hg).symm)
  have he : ∀ w, g (e w) = f w := fun w =>
    congrArg Subtype.val ((LinearEquiv.ofInjective g.toLinearMap hg).apply_symm_apply _)
  refine ⟨.mk e fun x => LinearMap.ext fun w => hg ?_⟩
  show g (e (σ x w)) = g (τ x (e w))
  rw [he, f.isIntertwining, g.isIntertwining, he]
theorem nonempty_equiv_of_ker_eq {σ : Representation ℂ G W} {τ : Representation ℂ G X} {π : Representation ℂ G V}
    (f : π.IntertwiningMap σ) (hf : Function.Surjective f) (g : π.IntertwiningMap τ) (hg : Function.Surjective g)
    (h : f.ker = g.ker) : Nonempty (σ.Equiv τ) := by
  let e : W ≃ₗ[ℂ] X := (f.toLinearMap.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ (congrArg Subrepresentation.toSubmodule h)).trans
      (g.toLinearMap.quotKerEquivOfSurjective hg))
  have he : ∀ v, e (f v) = g v := fun v => by
    have : (f.toLinearMap.quotKerEquivOfSurjective hf).symm (f v) = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    exact (congrArg ((Submodule.quotEquivOfEq _ _ (congrArg Subrepresentation.toSubmodule h)).trans
      (g.toLinearMap.quotKerEquivOfSurjective hg)) this).trans rfl
  refine ⟨.mk e fun x => LinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := hf w
  show e (σ x (f v)) = τ x (e (f v))
  rw [← f.isIntertwining, he, he, g.isIntertwining]
theorem IsSocle.equiv_of_embeds {σ : Representation ℂ G W} {τ : Representation ℂ G X} {π : Representation ℂ G V}
    (h : IsSocle σ π) (hτ : τ.IsIrreducible) (he : Embeds τ π) : Nonempty (τ.Equiv σ) := by
  obtain ⟨-, f, hf, hS⟩ := h
  obtain ⟨g, hg⟩ := he
  exact nonempty_equiv_of_range_eq g hg f hf (hS _ (isAtom_range hτ g hg))
def isotypic (σ : Representation ℂ G V) (τ : Representation ℂ G W) : Subrepresentation σ where
  toSubmodule := ⨆ f : τ.IntertwiningMap σ, LinearMap.range f.toLinearMap
  apply_mem_toSubmodule g v hv := by
    refine Submodule.iSup_induction _ (motive := fun v => σ g v ∈ ⨆ f : τ.IntertwiningMap σ, LinearMap.range f.toLinearMap)
      hv ?_ (by simp) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
    rintro f _ ⟨w, rfl⟩
    exact Submodule.mem_iSup_of_mem f ⟨τ g w, f.isIntertwining _ _ g w⟩
theorem apply_mem_isotypic {σ : Representation ℂ G V} {τ : Representation ℂ G W} (f : τ.IntertwiningMap σ) (w : W) :
    f w ∈ isotypic σ τ := Submodule.mem_iSup_of_mem f ⟨w, rfl⟩
theorem map_mem_isotypic {σ : Representation ℂ G V} {σ' : Representation ℂ G X} (φ : σ.IntertwiningMap σ')
    (τ : Representation ℂ G W) {v : V} (hv : v ∈ isotypic σ τ) : φ v ∈ isotypic σ' τ := by
  refine Submodule.iSup_induction _ (motive := fun v => φ v ∈ isotypic σ' τ) hv ?_ ?_ fun x y hx hy => ?_
  · rintro f _ ⟨w, rfl⟩
    exact apply_mem_isotypic (φ.comp f) w
  · rw [map_zero]; exact (isotypic σ' τ).toSubmodule.zero_mem
  · rw [map_add]; exact (isotypic σ' τ).toSubmodule.add_mem hx hy
def isotypicMap {σ : Representation ℂ G V} {σ' : Representation ℂ G X} (φ : σ.IntertwiningMap σ')
    (τ : Representation ℂ G W) :
    (isotypic σ τ).toRepresentation.IntertwiningMap (isotypic σ' τ).toRepresentation where
  toLinearMap := φ.toLinearMap.restrict fun _ hv => map_mem_isotypic φ τ hv
  isIntertwining' g := LinearMap.ext fun v => Subtype.ext (φ.isIntertwining _ _ g v)
@[simp] theorem isotypicMap_apply {σ : Representation ℂ G V} {σ' : Representation ℂ G X} (φ : σ.IntertwiningMap σ')
    (τ : Representation ℂ G W) (v : (isotypic σ τ).toSubmodule) : (isotypicMap φ τ v : X) = φ v := rfl
def charIdem [Fintype G] (σ : Representation ℂ G V) (τ : Representation ℂ G W) [FiniteDimensional ℂ W] : V →ₗ[ℂ] V :=
  ((Module.finrank ℂ W : ℂ) / Fintype.card G) • ∑ g : G, LinearMap.trace ℂ W (τ g⁻¹) • σ g
end General
section Idem
variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
def cosetSum (π : Representation ℂ G V) {H : Subgroup G} (U : Subgroup H) [Fintype (H ⧸ U)] : V →ₗ[ℂ] V :=
  ∑ q : H ⧸ U, π (q.out : H)
omit [TopologicalSpace G] [IsTopologicalGroup G] in

theorem out_apply (π : Representation ℂ G V) {H : Subgroup G} {U : Subgroup H} {v : V} (hv : ∀ u ∈ U, π (u : H) v = v)
    (h : H) : π ((h : H ⧸ U).out : H) v = π h v := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U h
  rw [hu, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hv u u.2]
theorem exists_normal_fix {π : Representation ℂ G V} (hπ : IsSmooth π) {H : Subgroup G} (hH : IsCompact (H : Set G))
    (v : V) : ∃ U : Subgroup H, U.Normal ∧ U.FiniteIndex ∧ ∀ u ∈ U, π (u : H) v = v := by
  haveI : CompactSpace H := isCompact_iff_compactSpace.1 hH
  let S : Subgroup H :=
    { carrier := {h | π h v = v}
      mul_mem' := fun {a b} ha hb => by
        show π (a * b) v = v
        rw [map_mul, Module.End.mul_apply, hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        show π (a : G)⁻¹ v = v
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  have ho : IsOpen (S : Set H) := (hπ v).preimage continuous_subtype_val
  haveI := S.quotient_finite_of_isOpen ho
  haveI := S.finiteIndex_of_finite_quotient
  exact ⟨S.normalCore, inferInstance, inferInstance, fun u hu => S.normalCore_le hu⟩
theorem isCompl_fixed_twKer {π : Representation ℂ G V} (hπ : IsSmooth π) {H : Subgroup G} (hH : IsCompact (H : Set G)) :
    IsCompl (fixed π H) (twKer π H 1) := by
  constructor
  · have key : ∀ v ∈ twKer π H 1, ∃ U₀ : Subgroup H, U₀.FiniteIndex ∧
        ∀ (U : Subgroup H) [U.Normal] [Fintype (H ⧸ U)], U ≤ U₀ → cosetSum π U v = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, u, rfl⟩ := hx
        obtain ⟨U₀, -, h0, hu⟩ := exists_normal_fix hπ hH u
        refine ⟨U₀, h0, fun U _ _ hU => ?_⟩
        simp only [MonoidHom.one_apply, Units.val_one, one_smul, map_sub, sub_eq_zero, cosetSum, LinearMap.sum_apply]
        refine Fintype.sum_equiv (Equiv.mulRight (n : H ⧸ U)) _ _ fun q => ?_
        have e : Equiv.mulRight (n : H ⧸ U) q = ((q.out * n : H) : H ⧸ U) := by
          rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl
        rw [e, out_apply π fun x hx => hu x (hU hx), Subgroup.coe_mul, map_mul, Module.End.mul_apply]
      | zero => exact ⟨⊤, inferInstance, fun U _ _ _ => map_zero _⟩
      | add x y _ _ hx hy =>
        obtain ⟨A, _, hA⟩ := hx
        obtain ⟨B, _, hB⟩ := hy
        exact ⟨A ⊓ B, inferInstance, fun U _ _ hU => by
          rw [map_add, hA U (hU.trans inf_le_left), hB U (hU.trans inf_le_right), add_zero]⟩
      | smul c x _ hx =>
        obtain ⟨A, h0, hA⟩ := hx
        exact ⟨A, h0, fun U _ _ hU => by rw [map_smul, hA U hU, smul_zero]⟩
    refine Submodule.disjoint_def.2 fun v hv hv' => ?_
    obtain ⟨U, _, hU⟩ := key v hv'
    letI := Fintype.ofFinite (H ⧸ U.normalCore)
    have h := hU U.normalCore U.normalCore_le
    rw [cosetSum, LinearMap.sum_apply, Finset.sum_congr rfl fun q _ => mem_fixed.1 hv _ (q.out : H).2,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at h
    exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · refine codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)
    obtain ⟨U, -, _, hU⟩ := exists_normal_fix hπ hH v
    letI := Fintype.ofFinite (H ⧸ U)
    have hc : (Fintype.card (H ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h1 : cosetSum π U v ∈ fixed π H := mem_fixed.2 fun h hh => by
      simp only [cosetSum, LinearMap.sum_apply, map_sum]
      refine Fintype.sum_equiv (MulAction.toPerm (⟨h, hh⟩ : H)) _ _ fun q => ?_
      conv_rhs => rw [MulAction.toPerm_apply, ← q.out_eq, MulAction.Quotient.smul_mk]
      rw [out_apply π hU, smul_eq_mul, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
    have h2 : cosetSum π U v - (Fintype.card (H ⧸ U) : ℂ) • v ∈ twKer π H 1 := by
      rw [cosetSum, LinearMap.sum_apply, Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const,
        ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun q _ => Submodule.subset_span ⟨q.out, v, by simp⟩
    have h3 := Submodule.smul_mem _ (Fintype.card (H ⧸ U) : ℂ)⁻¹
      (sub_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2))
    rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
def idem {π : Representation ℂ G V} (hπ : IsSmooth π) {H : Subgroup G} (hH : IsCompact (H : Set G)) : V →ₗ[ℂ] V :=
  (fixed π H).subtype ∘ₗ Submodule.linearProjOfIsCompl _ _ (isCompl_fixed_twKer hπ hH)
variable {π : Representation ℂ G V} (hπ : IsSmooth π) {H : Subgroup G} (hH : IsCompact (H : Set G))
end Idem
section Classes
variable {G : Type} [Group G] [TopologicalSpace G]
omit [TopologicalSpace G] in

def orbitMap {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (v : V) :
    (Representation.leftRegular ℂ G).IntertwiningMap ρ where
  toLinearMap := (LinearMap.applyₗ v ∘ₗ ρ.asAlgebraHom.toLinearMap : MonoidAlgebra ℂ G →ₗ[ℂ] V)
  isIntertwining' g := by
    ext h
    simp
omit [TopologicalSpace G] in

theorem orbitMap_surjective {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} (h : ρ.IsIrreducible)
    {v : V} (hv : v ≠ 0) : Function.Surjective (orbitMap ρ v) := by
  have h1 : v ∈ (orbitMap ρ v).range := ⟨MonoidAlgebra.single 1 1, by
    show ρ.asAlgebraHom (MonoidAlgebra.single 1 1) v = v
    simp⟩
  rcases eq_bot_or_eq_top (orbitMap ρ v).range with e | e
  · rw [e] at h1; exact absurd h1 hv
  · intro w
    have : w ∈ (orbitMap ρ v).range := e ▸ trivial
    exact this
variable (G) in

instance small_irrCl : Small.{0} (IrrCl G) := by
  have hv : ∀ c : IrrCl G, ∃ v : c.rep.V, v ≠ 0 := fun c =>
    haveI := Model.nontrivial_of_isIrreducible c.rep.irr
    exists_ne 0
  choose v hv using hv
  refine small_of_injective (f := fun c => (orbitMap c.rep.ρ (v c)).ker) fun c d h => ?_
  rw [← c.cl_rep, ← d.cl_rep]
  exact IrrRep.cl_eq_iff.2 (nonempty_equiv_of_ker_eq _ (orbitMap_surjective c.rep.irr (hv c)) _
    (orbitMap_surjective d.rep.irr (hv d)) h)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem cl_eq_iff_rep {σ : IrrRep G} {c : IrrCl G} : σ.cl = c ↔ Nonempty (σ.ρ.Equiv c.rep.ρ) := by
  conv_lhs => rw [← c.cl_rep]
  exact IrrRep.cl_eq_iff
def equivRep (σ : IrrRep G) : σ.ρ.Equiv σ.cl.rep.ρ := (cl_eq_iff_rep.1 rfl).some
variable [IsTopologicalGroup G]
def irrTwist (σ : IrrRep G) (χ : G →* ℂˣ) (hχ : IsSmoothChar χ) : IrrRep G :=
  ⟨σ.V, twist σ.ρ χ, isSmooth_twist σ.smooth hχ, isIrreducible_twist σ.irr χ⟩
def clTwist (c : IrrCl G) (χ : G →* ℂˣ) (hχ : IsSmoothChar χ) : IrrCl G := (irrTwist c.rep χ hχ).cl
end Classes
example {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W] {χ ψ : G →* ℂˣ} (h : χ ≠ ψ) (σ : Representation ℂ G W) :
    ¬ IsSocle σ ((ofChar χ).prod (ofChar ψ)) := fun hs => by
  obtain ⟨a⟩ := hs.equiv_of_embeds (isIrreducible_ofChar χ)
    ⟨.inl ℂ (ofChar χ) (ofChar ψ), fun _ _ e => congrArg Prod.fst e⟩
  obtain ⟨b⟩ := hs.equiv_of_embeds (isIrreducible_ofChar ψ)
    ⟨.inr ℂ (ofChar χ) (ofChar ψ), fun _ _ e => congrArg Prod.snd e⟩
  have h1 := Model.jhMult_ofChar_ne h
  rw [jhMult_congr_left (a.trans b.symm), jhMult_self (isIrreducible_ofChar ψ)] at h1
  exact one_ne_zero h1
end GlobalTheory.LocGL


