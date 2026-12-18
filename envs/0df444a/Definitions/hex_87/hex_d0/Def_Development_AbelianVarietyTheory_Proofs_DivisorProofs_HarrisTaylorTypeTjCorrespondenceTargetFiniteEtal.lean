-- Prove2me | Definitions.hex_87.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTypeTjCorrespondenceTargetFiniteEtal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTypeTjCorrespondenceTargetFiniteEtal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T04:19:16.303924+00:00
-- url     : https://prove2.me/theorems/87d0724e-fa29-5407-8d46-3ffabf1c964e
-- title:
--   Harris Taylor Type Tj Correspondence Target Finite Etal
-- statement:
--   Definitions and structural lemmas for Harris Taylor Type Tj Correspondence Target Finite Etal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTypeTjCorrespondenceTargetFiniteEtal.lean

import Mathlib
import Definitions.hex_f8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvExp
import Definitions.hex_48.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfValEq
import Definitions.hex_af.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTypeTjIsogeniesRepresentableStatement
import Definitions.hex_bf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDualPartsKilledOfPerfectPairingStatement
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeTorsionPointLocallyConstantGeomPoinStatement
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_0f.hex_8f.Thm_GlobalTheory_CompHt_LieTie_scale
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CubeLift_Reduces_scale
import Theorems.hex_9f.hex_b9.Thm_GlobalTheory_FlatDegreeCompare_IsUnder_pos
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_de.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_IsUnifBase_out
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_59.hex_1a.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_scale
import Theorems.hex_80.hex_94.Thm_GlobalTheory_KeyRoot_IsValAt_scale
import Theorems.hex_78.hex_61.Thm_GlobalTheory_KeyRoot_IsVal_scale
import Theorems.hex_b7.hex_09.Thm_GlobalTheory_LevActs_eta_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_d7.hex_27.Thm_GlobalTheory_LevelActionLaws_eta_congr
import Theorems.hex_74.hex_95.Thm_GlobalTheory_LevelCompare_eta_congr
import Theorems.hex_60.hex_da.Thm_GlobalTheory_LiftAut_eta_congr
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_24.hex_39.Thm_GlobalTheory_Moduli_LevelAction_eta_congr
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_ShortSpanCompare_ValueLaw_scale
import Theorems.hex_5a.hex_11.Thm_GlobalTheory_SiegelDescent_one_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_b7.hex_c1.Thm_GlobalTheory_UPel_HT_ESDual_eta_congr
import Theorems.hex_4e.hex_9a.Thm_GlobalTheory_UPel_HT_ES_IsPIsog_pos
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_20.hex_77.Thm_P2M_UpperTheory_Reformulated_B_FiniteTypeDescent_main__3dbb7f300c14
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
namespace GlobalTheory.UPel.HT.ESDual
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ} {S : Scheme.{0}}
def kerPts {A B : Over S} [GrpObj A] [GrpObj B] (ψ : A ⟶ B) [IsMonHom ψ] (T : Over S) : Subgroup (T ⟶ A) where
  carrier := {g | g ≫ ψ = 1}
  one_mem' := MonObj.one_comp ψ
  mul_mem' {x y} hx hy := by
    change (x * y) ≫ ψ = 1
    rw [MonObj.mul_comp, hx, hy, _root_.mul_one]
  inv_mem' {x} hx := by
    change x⁻¹ ≫ ψ = 1
    have h : (x⁻¹ * x) ≫ ψ = 1 := by rw [inv_mul_cancel, MonObj.one_comp]
    rwa [MonObj.mul_comp, hx, _root_.mul_one] at h
def kerAct {s : S ⟶ Sp R} {o o' : Obj b N s} (ψ : o.A ⟶ o'.A) [IsMonHom ψ]
    (h : ∀ a : D.O, o.act.act a ≫ ψ = ψ ≫ o'.act.act a) (T : Over S) (a : D.O) : kerPts ψ T →* kerPts ψ T :=
  MonoidHom.mk' (fun g => ⟨g.1 ≫ o.act.act a, by
      haveI := o'.act.hom a
      change (g.1 ≫ o.act.act a) ≫ ψ = 1
      rw [Category.assoc, h, ← Category.assoc, show g.1 ≫ ψ = 1 from g.2, MonObj.one_comp]⟩)
    fun x y => Subtype.ext (by
      haveI := o.act.hom a
      exact MonObj.mul_comp _ _ _)
section
variable {s : S ⟶ Sp R} {o o' : Obj b N s} (ψ : o.A ⟶ o'.A) [IsMonHom ψ]
  (h : ∀ a : D.O, o.act.act a ≫ ψ = ψ ≫ o'.act.act a) (T : Over S)
end
def relevel {S₁ S₂ : Scheme.{0}} {s₁ : S₁ ⟶ Sp R} {s₂ : S₂ ⟶ Sp R} {o₁ : Obj b N s₁} {o₂ : Obj b N s₂} {f : S₁ ⟶ S₂}
    (m : ObjMap o₁ o₂ f) (e : ℕ) {s₁' : S₁ ⟶ Sp R} {s₂' : S₂ ⟶ Sp R} (h₁ : s₁ = s₁') (h₂ : s₂ = s₂') :
    ObjMap (scale o₁ e h₁) (scale o₂ e h₂) f :=
  ⟨m.φ, m.φ₂, m.cart, m.sq, m.act, m.pol, fun _ => m.eta _⟩
def toScale {s s' s'' : S ⟶ Sp R} (o : Obj b N s) {e f : ℕ} (h : s = s') (h' : s' = s'')
    (hef : p ^ (e + f) ≡ 1 [MOD N]) : ObjMap o (scale (scale o e h) f h') (𝟙 S) :=
  ⟨(idMap o).φ, (idMap o).φ₂, (idMap o).cart, (idMap o).sq, (idMap o).act, (idMap o).pol, fun y => by
    have : (scale (scale o e h) f h').eta y = o.eta y := by
      show o.eta (p ^ e • p ^ f • y) = _
      rw [smul_smul, ← pow_add, eta_congr o hef (pow_pos (Fact.out : p.Prime).pos _)]
    rw [this]
    exact (idMap o).eta y⟩
def toBase {s s' : S ⟶ Sp R} (o : Obj b N s) (h : s = s') : ObjMap o (scale o 0 h) (𝟙 S) :=
  ⟨(idMap o).φ, (idMap o).φ₂, (idMap o).cart, (idMap o).sq, (idMap o).act, (idMap o).pol, fun y => by
    have : (scale o 0 h).eta y = o.eta y := by
      show o.eta (p ^ 0 • y) = _
      rw [pow_zero, one_smul]
    rw [this]
    exact (idMap o).eta y⟩
def ofBase {S₁ S₂ : Scheme.{0}} {s₁ s₁' : S₁ ⟶ Sp R} {s₂ : S₂ ⟶ Sp R} {o₁ : Obj b N s₁} {o₂ : Obj b N s₂}
    {f : S₁ ⟶ S₂} (m : ObjMap o₁ o₂ f) (h : s₁ = s₁') : ObjMap (scale o₁ 0 h) o₂ f :=
  ⟨m.φ, m.φ₂, m.cart, m.sq, m.act, m.pol, fun y => by
    have : (scale o₁ 0 h).eta y = o₁.eta y := by
      show o₁.eta (p ^ 0 • y) = _
      rw [pow_zero, one_smul]
    rw [this]
    exact m.eta y⟩
def castMap {S₁ S₂ : Scheme.{0}} {s₁ : S₁ ⟶ Sp R} {s₂ : S₂ ⟶ Sp R} {o₁ : Obj b N s₁} {o₂ : Obj b N s₂}
    {f g : S₁ ⟶ S₂} (m : ObjMap o₁ o₂ f) (h : f = g) : ObjMap o₁ o₂ g :=
  ⟨m.φ, m.φ₂, h ▸ m.cart, m.sq, m.act, m.pol, h ▸ m.eta⟩
end GlobalTheory.UPel.HT.ESDual


