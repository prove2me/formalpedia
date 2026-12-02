-- Prove2me | Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:36:52.262189+00:00
-- url     : https://prove2.me/theorems/36552e7a-abf6-5730-8543-d345eac846fa
-- title:
--   Map Wop Wmap
-- statement:
--   Definitions and structural lemmas for Map Wop Wmap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/MapWopWmap.lean

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
namespace UpperTheory.Gal.CertificateRingHomMap
open Module
universe u v
section Words
variable {F A J : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
def wop (T : J → A) (t : List J →₀ F) : A := t.sum fun w c => c • (w.map T).prod
def wmul (s t : List J →₀ F) : List J →₀ F := s.sum fun w a => t.sum fun w' b => Finsupp.single (w ++ w') (a * b)
def wmap {K : Type*} [CommSemiring K] (f : F →+* K) (t : List J →₀ F) : List J →₀ K := t.mapRange f f.map_zero
end Words
def Cert {F A J : Type*} [Field F] [Ring A] [Algebra F A] (T : J → A) (θ : J → F) (t : List J →₀ F) : Prop :=
  wop θ t = 1 ∧ IsIdempotentElem (wop T t) ∧ ∀ j, ∃ N : ℕ, (T j - algebraMap F A (θ j)) ^ N * wop T t = 0
example {F A J : Type*} [Field F] [Ring A] [Algebra F A] (θ : J → F) :
    Cert (fun j => algebraMap F A (θ j)) θ (Finsupp.single [] 1) :=
  ⟨by simp [wop], by simp [wop, IsIdempotentElem], fun _ => ⟨1, by simp [wop]⟩⟩
abbrev gen {F W J : Type*} [Field F] [AddCommGroup W] [Module F W] (T : J → End F W) (θ : J → F) : Submodule F W :=
  ⨅ j, (T j).maxGenEigenspace (θ j)
def ProjOne : Prop := ∀ (F : Type) [Field F] (A : Type u) [Ring A] [Algebra F A] [Module.Finite F A] (J : Type) (T : J → A),
  (∀ i j, Commute (T i) (T j)) → ∀ θ : J → F, ∃ t, Cert T θ t
def ProjTwo : Prop := ∀ (F K : Type) [Field F] [Field K] (e : F ≃+* K) (A : Type u) [Ring A] [Algebra F A] [Module.Finite F A]
  (I : Type) [Finite I] (B : I → Type v) [∀ i, Ring (B i)] [∀ i, Algebra K (B i)] [∀ i, Module.Finite K (B i)]
  (J : Type) (T : J → A) (S : ∀ i, J → B i), (∀ j j', Commute (T j) (T j')) → (∀ i j j', Commute (S i j) (S i j')) →
  ∀ θ : J → F, ∃ t, Cert T θ t ∧ ∀ i, Cert (S i) (fun j => e (θ j)) (wmap e.toRingHom t)
def CertProj : Prop := ∀ (F : Type) [Field F] (W : Type u) [AddCommGroup W] [Module F W] (J : Type) (T : J → End F W),
  (∀ i j, Commute (T i) (T j)) → ∀ (θ : J → F) (t : List J →₀ F), Cert T θ t → LinearMap.IsProj (gen T θ) (wop T t)
def ProjTrace : Prop := ∀ (F : Type) [Field F] (W : Type u) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  (U : Submodule F W) (p u : End F W), LinearMap.IsProj U p → ∀ h : ∀ x ∈ U, u x ∈ U,
  LinearMap.trace F W (u * p) = LinearMap.trace F U (u.restrict h)
def TracePow : Prop := ∀ (F : Type) [Field F] [CharZero F] (W : Type u) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  (q s : End F W), IsIdempotentElem q → q ≠ 0 → Commute q s → (∀ x, s (q x) = 0 → q x = 0) →
  ∀ j₀ : ℕ, ∃ j, j₀ ≤ j ∧ LinearMap.trace F W (q * s ^ j) ≠ 0
section Ext
open GlobalTheory.LKDef.HeckeTraceForms
def rop {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (r : H →₀ ℂ) (Φ : H → V) : H → V :=
  fun g => r.sum fun u a => a • Φ (g * u)
def KerForm {Γ H A V : Type} [Group Γ] [Group H] [Group A] [AddCommGroup V] [Module ℂ V] (ι : Γ →* H) (K : Subgroup H)
    (ξ : Representation ℂ Γ V) (c : H →* A) (φ : H → V) : Prop :=
  (∀ γ, ∀ k ∈ K, c (ι γ) = c k → c k = 1) ∧ (∀ γ u, c (ι γ) = 1 → c u = 1 → φ (ι γ * u) = ξ γ (φ u)) ∧
    ∀ k ∈ K, ∀ u, c k = 1 → c u = 1 → φ (u * k) = φ u
def ExtZero : Prop := ∀ (Γ H A V : Type) [Group Γ] [Group H] [Group A] [AddCommGroup V] [Module ℂ V] (ι : Γ →* H) (K : Subgroup H)
  (ξ : Representation ℂ Γ V) (c : H →* A) (φ : H → V), KerForm ι K ξ c φ →
  ∃ Φ ∈ forms ι K ξ, (∀ u, c u = 1 → Φ u = φ u) ∧ ∀ g, Φ g ≠ 0 → ∃ γ u k, c u = 1 ∧ k ∈ K ∧ g = ι γ * u * k
def CentralChar {Γ H Z V : Type} [Group Γ] [Group H] [Group Z] [AddCommGroup V] [Module ℂ V] (ι : Γ →* H) (K : Subgroup H)
    (ξ : Representation ℂ Γ V) (ζ : Z →* H) (ψ : Z →* ℂˣ) (Φ : H → V) : Prop :=
  (∀ z g, Φ (g * ζ z) = (ψ z : ℂ) • Φ g) ∧ (∀ z, ζ z ∈ K → ψ z = 1) ∧
    ∀ z γ (a : ℂ), ζ z = ι γ → (∀ v, ξ γ v = a • v) → (ψ z : ℂ) = a
def CentralEig : Prop := ∀ (Γ H Z V : Type) [Group Γ] [Group H] [Group Z] [AddCommGroup V] [Module ℂ V] (ι : Γ →* H)
  (K : Subgroup H) (ξ : Representation ℂ Γ V) [FiniteDimensional ℂ (forms ι K ξ)] (ζ : Z →* H), (∀ z g, ζ z * g = g * ζ z) →
  ∀ M : Submodule ℂ (H → V), M ≤ forms ι K ξ → M ≠ ⊥ → (∀ Φ ∈ M, ∀ z, (fun g => Φ (g * ζ z)) ∈ M) →
  ∃ Φ ∈ M, Φ ≠ 0 ∧ ∃ ψ : Z →* ℂˣ, CentralChar ι K ξ ζ ψ Φ
def ExtEig : Prop := ∀ (Γ H A Z V : Type) [Group Γ] [Group H] [Group A] [Group Z] [AddCommGroup V] [Module ℂ V] (ι : Γ →* H)
  (K : Subgroup H) (ξ : Representation ℂ Γ V) [FiniteDimensional ℂ (forms ι K ξ)] (c : H →* A) (ζ : Z →* H),
  (∀ z g, ζ z * g = g * ζ z) → ∀ φ : H → V, KerForm ι K ξ c φ → (∃ u, c u = 1 ∧ φ u ≠ 0) →
  ∀ (J : Type) (r : J → H →₀ ℂ) (θ : J → ℂ), (∀ j, ∀ u ∈ (r j).support, c u = 1) →
    (∀ j, ∀ Φ ∈ forms ι K ξ, rop (r j) Φ ∈ forms ι K ξ) → (∀ j u, c u = 1 → rop (r j) φ u = θ j • φ u) →
  ∃ Φ ∈ forms ι K ξ, Φ ≠ 0 ∧ (∀ j, rop (r j) Φ = θ j • Φ) ∧ ∃ ψ : Z →* ℂˣ, CentralChar ι K ξ ζ ψ Φ
def ExtHecke : Prop := ∀ (Γ H A Z V : Type) [Group Γ] [Group H] [Group A] [Group Z] [AddCommGroup V] [Module ℂ V] (ι : Γ →* H)
  (K : Subgroup H) (ξ : Representation ℂ Γ V) [FiniteDimensional ℂ (forms ι K ξ)] (c : H →* A) (ζ : Z →* H),
  (∀ z g, ζ z * g = g * ζ z) → ∀ φ : H → V, KerForm ι K ξ c φ → (∃ u, c u = 1 ∧ φ u ≠ 0) →
  ∀ (J : Type) (F : J → H → ℂ) (z : J → Z) (T : J → (forms ι K ξ →ₗ[ℂ] forms ι K ξ)) (θ : J → ℂ),
    (∀ j, IsHecke ι K ξ (F j) (T j)) → (∀ j, ∀ k ∈ K, ∀ g, F j (g * k) = F j g) →
    (∀ j, Set.Finite {h : H ⧸ K | F j h.out ≠ 0}) →
    (∀ j g, F j g ≠ 0 → ∃ u k, c u = 1 ∧ k ∈ K ∧ g = u * ζ (z j) * k) →
    (∀ j u, c u = 1 → ∑ᶠ h : c.ker ⧸ K.subgroupOf c.ker, F j ((h.out : H) * ζ (z j)) • φ (u * (h.out : H)) = θ j • φ u) →
  ∃ Φ : forms ι K ξ, Φ ≠ 0 ∧ ∃ ψ : Z →* ℂˣ, CentralChar ι K ξ ζ ψ Φ ∧ ∀ j, T j Φ = (θ j * (ψ (z j) : ℂ)) • Φ
end Ext
end UpperTheory.Gal.CertificateRingHomMap
end


