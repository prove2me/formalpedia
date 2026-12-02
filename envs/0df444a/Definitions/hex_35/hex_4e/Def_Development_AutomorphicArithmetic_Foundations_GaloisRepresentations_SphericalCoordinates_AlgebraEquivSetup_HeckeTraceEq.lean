-- Prove2me | Definitions.hex_35.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_HeckeTraceEq
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_HeckeTraceEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:44:48.19518+00:00
-- url     : https://prove2.me/theorems/354efa94-a178-5ef4-908d-679e0b4bb05a
-- title:
--   Hecke Trace Eq
-- statement:
--   Definitions and structural lemmas for Hecke Trace Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/HeckeTraceEq.lean

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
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
import Theorems.hex_62.hex_e2.Thm_UpperTheory_Gal_CertificateRingHomMap_wop_single
import Theorems.hex_40.hex_bc.Thm_UpperTheory_Gal_CertificateRingHomMap_wop_zero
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
attribute [local simp] UpperTheory.Gal.CertificateRingHomMap.wop_single
attribute [local simp] UpperTheory.Gal.CertificateRingHomMap.wop_zero


set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.LKDef.HeckeTraceForms
open scoped Classical
namespace UpperTheory.Gal.W2.Seed
structure Loc (X M : Type) [Group X] [Group M] where
  pr : X →* M
  loc : M →* X
  pr_loc : ∀ x, pr (loc x) = x
  comm : ∀ x g, pr g = 1 → loc x * g = g * loc x
def Loc.self (X : Type) [Group X] : Loc X X := ⟨MonoidHom.id X, MonoidHom.id X, fun _ => rfl, fun x g h => by
  have : g = 1 := h
  simp [this]⟩
variable {X M M' : Type} [Group X] [Group M] [Group M']
def Loc.Fact (L : Loc X M) (K : Subgroup X) (Kw : Subgroup M) : Prop := (∀ x ∈ Kw, L.loc x ∈ K) ∧ ∀ g ∈ K, L.pr g ∈ Kw
def Loc.Apart (L : Loc X M) (L' : Loc X M') : Prop := (∀ x, L.pr (L'.loc x) = 1) ∧ ∀ x, L'.pr (L.loc x) = 1
def tyFn (J : Subgroup M) (ψ : J →* ℂˣ) (g : M) : ℂ := if h : g ∈ J then (((ψ ⟨g, h⟩)⁻¹ : ℂˣ) : ℂ) else 0
structure TyLev (X M : Type) [Group X] [Group M] where
  L : Loc X M
  K : Subgroup X
  K₀ : Subgroup X
  J : Subgroup M
  ψ : J →* ℂˣ
  fact : L.Fact K J
  le : K₀ ≤ K
  ker : ∀ k ∈ K₀, ∀ h, ψ ⟨L.pr k, h⟩ = 1
  idx : K₀.relIndex K ≠ 0
  cms : IsCommensurated K₀
def TyLev.triv : TyLev Unit Unit where
  L := Loc.self Unit
  K := ⊤
  K₀ := ⊤
  J := ⊤
  ψ := 1
  fact := ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  le := le_rfl
  ker _ _ _ := rfl
  idx := by simp
  cms _ := by simp [Subgroup.relIndex_top_right, Subgroup.index_ne_zero_of_finite]
namespace TyLev
variable (T : TyLev X M)
def tf (h : X) (g : X) : ℂ := ((T.K₀.relIndex T.K : ℕ) : ℂ)⁻¹ * tyFn T.J T.ψ (T.L.pr g) * dosetInd ℂ T.K h g
def admitted (f : X → ℂ) : Prop :=
  f ∈ Hecke ℂ T.K₀ ∧ (∀ g, f g ≠ 0 → T.L.pr g ∈ T.J) ∧ ∀ (j : T.J) g, f (g * T.L.loc j) = (((T.ψ j)⁻¹ : ℂˣ) : ℂ) * f g
def IsTy {V : Type} [AddCommGroup V] [Module ℂ V] (Φ : X → V) : Prop :=
  ∀ k (hk : k ∈ T.K) g, Φ (g * k) = ((T.ψ ⟨T.L.pr k, T.fact.2 k hk⟩ : ℂˣ) : ℂ) • Φ g
def Cen (z : X) : Prop := (∀ g, z * g = g * z) ∧ T.L.pr z = 1
end TyLev
def wfn {J : Type} (K : Subgroup X) (F : J → X → ℂ) (w : List J) (f : X → ℂ) : X → ℂ := w.foldr (fun j acc => conv K (F j) acc) f
def tens {X₂ : Type} [Group X₂] (f : X → ℂ) (K₂ : Subgroup X₂) (h : X × X₂) : ℂ := f h.1 * Set.indicator (K₂ : Set X₂) 1 h.2
def hop {Γ H V : Type} [Group Γ] [Group H] [AddCommGroup V] [Module ℂ V] (ι : Γ →* H) (K : Subgroup H) (ξ : Representation ℂ Γ V)
    (F : H → ℂ) : Module.End ℂ (forms ι K ξ) := if h : ∃ T, IsHecke ι K ξ F T then h.choose else 0
def TfAdm : Prop := ∀ (X M : Type) [Group X] [Group M] (T : TyLev X M) (h : X), T.L.pr h = 1 →
  T.admitted (T.tf h) ∧ (∀ k (hk : k ∈ T.K) g, T.tf h (k * g) = (((T.ψ ⟨T.L.pr k, T.fact.2 k hk⟩)⁻¹ : ℂˣ) : ℂ) * T.tf h g ∧
    T.tf h (g * k) = (((T.ψ ⟨T.L.pr k, T.fact.2 k hk⟩)⁻¹ : ℂˣ) : ℂ) * T.tf h g)
def ConvAdm : Prop := ∀ (X M : Type) [Group X] [Group M] (T : TyLev X M) (f f' : X → ℂ), T.admitted f → T.admitted f' → T.admitted (conv T.K₀ f f')
def ConvSupp : Prop := ∀ (X : Type) [Group X] (K : Subgroup X) (f f' : X → ℂ) (g : X), conv K f f' g ≠ 0 →
  ∃ x y, f x ≠ 0 ∧ f' y ≠ 0 ∧ g = x * y
def TfAct : Prop := ∀ (X M M' : Type) [Group X] [Group M] [Group M'] (T : TyLev X M) (L' : Loc X M') (Kw : Subgroup M'),
  L'.Fact T.K Kw → T.L.Apart L' → ∀ (t : M') (z : X), T.Cen z → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (Φ : X → V), T.IsTy Φ →
  ∀ g, hAct T.K₀ (T.tf (L'.loc t * z)) Φ g = ∑ᶠ x : M' ⧸ Kw, dosetInd ℂ Kw t x.out • Φ (g * z * L'.loc x.out)
def TfCen : Prop := ∀ (X M : Type) [Group X] [Group M] (T : TyLev X M) (z : X), T.Cen z →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (Φ : X → V), T.IsTy Φ → ∀ g, hAct T.K₀ (T.tf z) Φ g = Φ (g * z)
def TfIdem : Prop := ∀ (X M : Type) [Group X] [Group M] (T : TyLev X M) (h : X), T.L.pr h = 1 →
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (Φ : X → V), (∀ k ∈ T.K₀, ∀ g, Φ (g * k) = Φ g) → T.IsTy (hAct T.K₀ (T.tf h) Φ)) ∧
  conv T.K₀ (T.tf h) (T.tf 1) = T.tf h ∧ conv T.K₀ (T.tf 1) (T.tf h) = T.tf h
def TfMulCen : Prop := ∀ (X M : Type) [Group X] [Group M] (T : TyLev X M) (h z : X), T.L.pr h = 1 → T.Cen z →
  conv T.K₀ (T.tf z) (T.tf h) = T.tf (h * z) ∧ conv T.K₀ (T.tf h) (T.tf z) = T.tf (h * z)
def TfMulL : Prop := ∀ (X M M' : Type) [Group X] [Group M] [Group M'] (T : TyLev X M) (L' : Loc X M') (Kw : Subgroup M'),
  L'.Fact T.K Kw → T.L.Apart L' → ∀ (t : M') (r : X), T.L.pr r = 1 → L'.pr r = 1 →
  conv T.K₀ (T.tf (L'.loc t)) (T.tf r) = T.tf (L'.loc t * r)
def TfMulR : Prop := ∀ (X M M' : Type) [Group X] [Group M] [Group M'] (T : TyLev X M) (L' : Loc X M') (Kw : Subgroup M'),
  L'.Fact T.K Kw → T.L.Apart L' → ∀ (t : M') (r : X), T.L.pr r = 1 → L'.pr r = 1 →
  conv T.K₀ (T.tf r) (T.tf (L'.loc t)) = T.tf (L'.loc t * r)
def TfLoc : Prop := ∀ (X M M' : Type) [Group X] [Group M] [Group M'] (T : TyLev X M) (L' : Loc X M') (Kw : Subgroup M'),
  L'.Fact T.K Kw → T.L.Apart L' → ∀ (t t' : M') (g : X),
  conv T.K₀ (T.tf (L'.loc t)) (T.tf (L'.loc t')) g =
    T.tf 1 (g * (L'.loc (L'.pr g))⁻¹) * conv Kw (dosetInd ℂ Kw t) (dosetInd ℂ Kw t') (L'.pr g)
def ConvRing : Prop := ∀ (X : Type) [Group X] (K : Subgroup X), IsCommensurated K → ∀ f ∈ Hecke ℂ K, ∀ f' ∈ Hecke ℂ K,
  conv K f f' ∈ Hecke ℂ K ∧ ∀ f'' ∈ Hecke ℂ K, conv K (conv K f f') f'' = conv K f (conv K f' f'')
def TfComm : Prop := ∀ (X M M' M'' : Type) [Group X] [Group M] [Group M'] [Group M''] (T : TyLev X M) (L' : Loc X M') (Kw : Subgroup M'),
  L'.Fact T.K Kw → T.L.Apart L' → ∀ z z' : X, T.Cen z → T.Cen z' → ∀ t : M',
  (∀ (L'' : Loc X M'') (t' : M''), T.L.Apart L'' → L'.Apart L'' →
    conv T.K₀ (T.tf (L'.loc t * z)) (T.tf (L''.loc t' * z')) = conv T.K₀ (T.tf (L''.loc t' * z')) (T.tf (L'.loc t * z))) ∧
  ∀ t' : M', conv Kw (dosetInd ℂ Kw t) (dosetInd ℂ Kw t') = conv Kw (dosetInd ℂ Kw t') (dosetInd ℂ Kw t) →
    conv T.K₀ (T.tf (L'.loc t * z)) (T.tf (L'.loc t' * z')) = conv T.K₀ (T.tf (L'.loc t' * z')) (T.tf (L'.loc t * z))
def HopAct : Prop := ∀ (Γ X X₂ V : Type) [Group Γ] [Group X] [Group X₂] [AddCommGroup V] [Module ℂ V] (ι : Γ →* X × X₂)
  (K : Subgroup X) (K₂ : Subgroup X₂) (ξ : Representation ℂ Γ V), IsCommensurated K → ∀ f ∈ Hecke ℂ K,
  ∀ (Φ : forms ι (K.prod K₂) ξ) (g : X) (g₂ : X₂),
    (hop ι (K.prod K₂) ξ (tens f K₂) Φ : X × X₂ → V) (g, g₂) = hAct K f (fun x => (Φ : X × X₂ → V) (x, g₂)) g
def HopConv : Prop := ∀ (Γ X X₂ V : Type) [Group Γ] [Group X] [Group X₂] [AddCommGroup V] [Module ℂ V] (ι : Γ →* X × X₂)
  (K : Subgroup X) (K₂ : Subgroup X₂) (ξ : Representation ℂ Γ V), IsCommensurated K → ∀ f ∈ Hecke ℂ K, ∀ f' ∈ Hecke ℂ K,
  hop ι (K.prod K₂) ξ (tens (conv K f f') K₂) = hop ι (K.prod K₂) ξ (tens f K₂) * hop ι (K.prod K₂) ξ (tens f' K₂)
def HopWord : Prop := ∀ (Γ X X₂ V J : Type) [Group Γ] [Group X] [Group X₂] [AddCommGroup V] [Module ℂ V] (ι : Γ →* X × X₂)
  (K : Subgroup X) (K₂ : Subgroup X₂) (ξ : Representation ℂ Γ V), IsCommensurated K → ∀ F : J → X → ℂ, (∀ j, F j ∈ Hecke ℂ K) →
  ∀ f ∈ Hecke ℂ K, ∀ t : List J →₀ ℂ, FiniteDimensional ℂ (forms ι (K.prod K₂) ξ) →
  LinearMap.trace ℂ _ (CertificateRingHomMap.wop (fun j => hop ι (K.prod K₂) ξ (tens (F j) K₂)) t * hop ι (K.prod K₂) ξ (tens f K₂)) =
    t.sum fun w c => c * heckeTrace ι (K.prod K₂) ξ (tens (wfn K F w f) K₂)
def ExtP : Prop := ∀ (Γ X X₂ V : Type) [Group Γ] [Group X] [Group X₂] [AddCommGroup V] [Module ℂ V] (ι : Γ →* X × X₂)
  (K : Subgroup X) (K₂ : Subgroup X₂) (ξ : Representation ℂ Γ V) (φ : X → V),
  (∀ γ, (ι γ).2 ∈ K₂ → ∀ g, φ ((ι γ).1 * g) = ξ γ (φ g)) → (∀ k ∈ K, ∀ g, φ (g * k) = φ g) →
  ∃ Φ : forms ι (K.prod K₂) ξ, (∀ g, (Φ : X × X₂ → V) (g, 1) = φ g) ∧
    ∀ g₂ : X₂, (∀ g, (Φ : X × X₂ → V) (g, g₂) = 0) ∨ ∃ γ, ∀ g, (Φ : X × X₂ → V) (g, g₂) = ξ γ (φ ((ι γ).1⁻¹ * g))
def ExtPEig : Prop := ∀ (Γ X X₂ V J : Type) [Group Γ] [Group X] [Group X₂] [AddCommGroup V] [Module ℂ V] (ι : Γ →* X × X₂)
  (K : Subgroup X) (K₂ : Subgroup X₂) (ξ : Representation ℂ Γ V), IsCommensurated K → ∀ φ : X → V, φ ≠ 0 →
  (∀ γ, (ι γ).2 ∈ K₂ → ∀ g, φ ((ι γ).1 * g) = ξ γ (φ g)) → (∀ k ∈ K, ∀ g, φ (g * k) = φ g) →
  ∀ (F : J → X → ℂ) (θ : J → ℂ), (∀ j, F j ∈ Hecke ℂ K) → (∀ j, hAct K (F j) φ = θ j • φ) →
  ∃ Φ : forms ι (K.prod K₂) ξ, Φ ≠ 0 ∧ ∀ j, hop ι (K.prod K₂) ξ (tens (F j) K₂) Φ = θ j • Φ
def FormsConj : Prop := ∀ (Γ Γ' H V J : Type) [Group Γ] [Group Γ'] [Group H] [AddCommGroup V] [Module ℂ V] (ι : Γ →* H) (ι' : Γ' →* H)
  (K : Subgroup H) (ξ : Representation ℂ Γ V) (ξ' : Representation ℂ Γ' V) (e : Γ' →* Γ) (h₀ : H) (y : V ≃ₗ[ℂ] V),
  (∀ γ, ι' γ = h₀ * ι (e γ) * h₀⁻¹) → (∀ γ v, ξ' γ (y v) = y (ξ (e γ) v)) →
  ∀ (F : J → H → ℂ) (θ : J → ℂ), (∀ j, ∃ T, IsHecke ι K ξ (F j) T) → (∀ j, ∃ T, IsHecke ι' K ξ' (F j) T) →
  (∀ j, Set.Finite {x : H ⧸ K | F j x.out ≠ 0}) →
  ∀ Φ : forms ι K ξ, Φ ≠ 0 → (∀ j, hop ι K ξ (F j) Φ = θ j • Φ) →
  ∃ Φ' : forms ι' K ξ', Φ' ≠ 0 ∧ ∀ j, hop ι' K ξ' (F j) Φ' = θ j • Φ'
def FormsFin : Prop := ∀ (Γ H V : Type) [Group Γ] [Group H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ι : Γ →* H)
  (K : Subgroup H) (ξ : Representation ℂ Γ V), Finite (DoubleCoset.Quotient (ι.range : Set H) (K : Set H)) →
  FiniteDimensional ℂ (forms ι K ξ)
def NZAbs : Prop := ∀ (Q : Type) [Fintype Q] (W : Q → Type) [∀ q, AddCommGroup (W q)] [∀ q, Module ℂ (W q)]
  [∀ q, FiniteDimensional ℂ (W q)] (J : Type) (T : ∀ q, J → Module.End ℂ (W q)) (θ : J → ℂ) (j₀ : J) (B : ∀ q, Module.End ℂ (W q)),
  (∀ q i j, Commute (T q i) (T q j)) → (∀ q j, Commute (B q) (T q j)) → θ j₀ = 1 → (∀ q, IsIdempotentElem (T q j₀)) →
  (∀ q x, B q (T q j₀ x) = 0 → T q j₀ x = 0) → (∃ q x, x ≠ 0 ∧ ∀ j, T q j x = θ j • x) →
  ∀ t : List J →₀ ℂ, (∀ q, CertificateRingHomMap.Cert (T q) θ t) → ∃ k, 1 ≤ k ∧ ∑ q, LinearMap.trace ℂ _ (CertificateRingHomMap.wop (T q) t * B q ^ k) ≠ 0
end UpperTheory.Gal.W2.Seed


