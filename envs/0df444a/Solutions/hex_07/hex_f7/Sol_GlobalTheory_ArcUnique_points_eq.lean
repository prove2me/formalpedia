-- Prove2me | solution 1 for GlobalTheory.ArcUnique.points_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:10.16907+00:00
-- url     : https://prove2.me/submissions/cc20c15f-b30b-43a9-a2fd-1b920c87144c

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_71.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AdmissibleBasePowerSeries
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_30.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataIsoOfTwoWitnessesStatement
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericIsoOfUniformisationsIsoDataStatement
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_8b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjMapIdCompCancel
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_37.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationData
import Theorems.hex_3f.hex_1f.Thm_GlobalTheory_ArcUnique_isFibre_of_sabMap
import Theorems.hex_63.hex_31.Thm_GlobalTheory_ArcUnique_IsFibre_precomp
import Theorems.hex_c8.hex_23.Thm_GlobalTheory_ArcUnique_IsFibre_cancel
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f2.hex_b8.Thm_GlobalTheory_ObjComp_objMap_comp
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_c0.hex_c3.Thm_GlobalTheory_UU_Lvl_precomp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e4.hex_a8.Thm_GlobalTheory_exists_sabMap_of_lbIso
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ArcUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H}
namespace GlobalTheory.ArcUnique
theorem _root_.solution (Xo : Moduli D l) (c : Coeff l)
    (o : Obj D l (baseKA l) (pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s))
    (m0 : ObjMap o Xo.univ (pullback.fst _ _)) {T T' : Scheme.{0}} [IsReduced T'] (j : T' ⟶ T) {A : Over T} [GrpObj A]
    {act : 𝓞 E → (A ⟶ A)} {L : LB A.left} (hL : L.IsLB) {y y' : T ⟶ Xo.XF c} {φ φ' : A.left ⟶ o.t.G.left}
    (h : IsFibre A act L o.t y φ) (h' : IsFibre A act L o.t y' φ')
    (e₂ : y ≫ pullback.snd _ _ = y' ≫ pullback.snd _ _)
    (hA : ∀ v (x : Over.mk j ⟶ A), x.left ≫ φ = j ≫ y ≫ (o.etaA v).left → x.left ≫ φ' = j ≫ y' ≫ (o.etaA v).left)
    (hM : ∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∀ x : Over.mk j ⟶ A,
      x.left ≫ φ = j ≫ y ≫ (o.eta v).left → x.left ≫ φ' = j ≫ y' ≫ (o.eta v).left) : j ≫ y = j ≫ y' := by
  obtain ⟨o', ⟨m⟩⟩ := obj_pull E H D l (KA l) (KA l) (baseKA l) (baseKA l) (RingHom.id _) _ T' _
    (((j ≫ y) ≫ pullback.fst _ _) ≫ Xo.s) (j ≫ y) rfl rfl
    ((Category.assoc _ _ _).symm.trans ((Category.comp_id _).symm.trans
      (congrArg ((((j ≫ y) ≫ pullback.fst _ _) ≫ Xo.s) ≫ ·) (Spec.map_id _).symm))) o
  obtain ⟨ρ, e₁, g, ha, hi⟩ := h.cancel hL o'.t.PP.isLB (isFibre_of_sabMap m.toSABMap) rfl
  obtain ⟨f₁, f₂, f₃⟩ := h'.precomp hL o'.t.PP.isLB g ha hi
  have := o'.proper
  obtain ⟨m', hm'⟩ := exists_sabMap_of_lbIso E H _ _ o.t o'.t (j ≫ y') (ρ ≫ φ')
    ⟨inferInstance, fun s _ K _ _ t _ => inferInstance⟩ f₁ f₂ f₃
  have key : ∀ (x : 𝟙_ (Over T') ⟶ o'.t.G) (z : 𝟙_ (Over (Xo.XF c)) ⟶ o.t.G),
      x.left ≫ m.toSABMap.φ = (j ≫ y) ≫ z.left →
      (∀ x : Over.mk j ⟶ A, x.left ≫ φ = j ≫ y ≫ z.left → x.left ≫ φ' = j ≫ y' ≫ z.left) →
      x.left ≫ m'.φ = (j ≫ y') ≫ z.left := fun x z hx hz => by
    have := hz (Over.homMk (x.left ≫ ρ) (by
      show (x.left ≫ ρ) ≫ A.hom = j
      rw [Category.assoc, g.1.w, ← Category.assoc, Over.w]
      exact Category.id_comp _)) (by
        show (x.left ≫ ρ) ≫ φ = _
        rw [Category.assoc, e₁, hx, Category.assoc])
    rw [hm']
    exact (Category.assoc _ _ _).symm.trans (this.trans (Category.assoc _ _ _).symm)
  have a₁ : ∀ a, (o'.eta a).left ≫ m'.φ = (j ≫ y') ≫ (o.eta a).left := fun a => by
    have : a ∈ (l.Mb ⊔ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E)) • (⊤ : Submodule (𝓞 E) D.La) := by
      rw [l.coprime, Submodule.top_smul]; trivial
    rw [Submodule.sup_smul] at this
    obtain ⟨v₁, h₁, v₂, h₂, rfl⟩ := Submodule.mem_sup.1 this
    rw [o'.eta_add, o.eta_add, o'.eta_ker _ h₁, o.eta_ker _ h₁, _root_.one_mul, _root_.one_mul]
    exact key _ _ (m.eta v₂) (hM v₂ h₂)
  have a₂ : ∀ a, (o'.etaA a).left ≫ m'.φ = (j ≫ y') ≫ (o.etaA a).left := fun a => key _ _ (m.etaA a) (hA a)
  have comp : ∀ (g : T' ⟶ Xo.XF c), ObjMap o' o g → Nonempty (ObjMap o' Xo.univ (g ≫ pullback.fst _ _)) :=
    fun g u => (ObjComp.objMap_comp m0 u).nonempty
  have e₃ : (j ≫ y) ≫ pullback.snd _ _ = (j ≫ y') ≫ pullback.snd _ _ := by rw [Category.assoc, e₂, Category.assoc]
  refine pullback.hom_ext ?_ e₃
  refine (Xo.rep _ _ inferInstance o').unique ⟨rfl, comp _ m⟩ ⟨?_, comp _ ⟨m', a₁, a₂⟩⟩
  rw [Category.assoc (j ≫ y'), Category.assoc (j ≫ y), pullback.condition, ← Category.assoc, ← e₃, Category.assoc]
end GlobalTheory.ArcUnique
