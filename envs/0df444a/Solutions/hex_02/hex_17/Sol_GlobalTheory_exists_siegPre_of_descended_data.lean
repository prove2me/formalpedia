-- Prove2me | solution 1 for GlobalTheory.exists_siegPre_of_descended_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:34.553723+00:00
-- url     : https://prove2.me/submissions/3df2a7e2-c58b-4529-a0f7-44640c05f21a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgClosedJoinOfTwoFieldExtensions
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeDescentSmoothDimensionStatement
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleTrivialIsoDescendFieldStatement
import Definitions.hex_14.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingFieldExtensionIffStatement
import Definitions.hex_62.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelObjectOfDescendedData
import Theorems.hex_9d.hex_ee.Thm_GlobalTheory_SiegelDescent_isPullback_square
import Theorems.hex_73.hex_6c.Thm_GlobalTheory_SiegelDescent_lift_square
import Theorems.hex_79.hex_31.Thm_GlobalTheory_SiegelDescent_exists_liftHom
import Theorems.hex_5a.hex_11.Thm_GlobalTheory_SiegelDescent_one_comp
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_SiegelDescent_weilIs_congr
import Theorems.hex_d5.hex_59.Thm_GlobalTheory_SiegelDescent_lbIso_square
import Theorems.hex_57.hex_d7.Thm_GlobalTheory_SiegelDescent_exists_gen_of_lbIso
import Theorems.hex_09.hex_1f.Thm_GlobalTheory_SiegelDescent_prod_zpow_single
import Theorems.hex_14.hex_c7.Thm_GlobalTheory_FieldBaseChange_epi_and_isMonHom_iff
import Theorems.hex_30.hex_9b.Thm_GlobalTheory_T_abelian_scheme_descent_smooth_dimension
import Theorems.hex_57.hex_18.Thm_GlobalTheory_T_lineBundle_trivial_iso_descend_field
import Theorems.hex_95.hex_2b.Thm_GlobalTheory_T_weilPairing_fieldExtension_iff
import Theorems.hex_74.hex_b2.Thm_GlobalTheory_exists_algClosed_join_of_two_field_extensions
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory
open SiegelDescent
namespace GlobalTheory
theorem _root_.solution : ∀ (h M : ℕ) (o : Type) [CommRing o] (ζ : o) (K₀ K : Type) [Field K₀] [Field K] (i : K₀ →+* K) (s₀ : Sp K₀ ⟶ Sp o) (s : Sp K ⟶ Sp o) (c : SiegPre h M ζ s) (A₀ : Over (Sp K₀)) [GrpObj A₀] (φ : c.A.left ⟶ A₀.left) (φ₂ : (G2 c.A).left ⟶ (G2 A₀).left) (P₀ : LB (G2 A₀).left) (lev₀ : Fin h ⊕ Fin h → (𝟙_ (Over (Sp K₀)) ⟶ A₀)), s = spMap i ≫ s₀ → IsGrpPullback c.A A₀ (spMap i) φ → IsSquare φ φ₂ → P₀.IsLB → LBIso c.P (P₀.pull φ₂) → (∀ u, (c.lev (Pi.single u 1)).left ≫ φ = spMap i ≫ (lev₀ u).left) → ∃ c₀ : SiegPre h M ζ s₀, SiegPB c c₀ (spMap i) := by
  intro h M o _ ζ K₀ K _ _ i s₀ s c A₀ _ φ φ₂ P₀ lev₀ hs hp sq hP₀ hw hlev
  have ab : IsAbelianScheme A₀ := (T.abelian_scheme_descent_smooth_dimension K₀ K i A₀ c.A φ hp c.ab).1
  haveI := ab.comm
  haveI := ab.smooth
  haveI := ab.proper
  haveI := ab.geomConnected
  have epi : ∀ (F F' : Type) [Field F] [Field F'] (j : F →+* F'), Epi (spMap j) := fun F F' _ _ j =>
    ((_root_.GlobalTheory.FieldBaseChange.epi_and_isMonHom_iff F F' j).1 _ _ (𝟙 _) (𝟙 _) (spMap j) (IsPullback.of_vert_isIso ⟨by simp⟩)).1
  have hφ : φ ≫ A₀.hom = c.A.hom ≫ spMap i := hp.1.w
  have one := one_comp hp c.A A₀ φ hφ
  have idφ : (𝟙 c.A : c.A ⟶ c.A).left ≫ φ = φ ≫ (𝟙 A₀ : A₀ ⟶ A₀).left := by simp
  have gen := (T.lineBundle_trivial_iso_descend_field K₀ K i _ _ A₀.hom c.A.hom φ inferInstance inferInstance inferInstance hp.1).1
  have rig : ∀ (a : c.A ⟶ c.A ⊗ c.A) (a₀ : A₀ ⟶ A₀ ⊗ A₀), a.left ≫ φ₂ = φ ≫ a₀.left →
      (∃ t : (c.P.pull a.left).Gen, t.IsGen) → ∃ t : (P₀.pull a₀.left).Gen, t.IsGen := fun a a₀ e ht =>
    gen _ (pull_isLB hP₀ _) (exists_gen_of_lbIso (pull_isLB c.isLB _) (pull_isLB (pull_isLB hP₀ _) _)
      (lbIso_square c.isLB hP₀ hw e) ht)
  have symm : LBIso P₀ (P₀.pull (lift (snd A₀ A₀) (fst A₀ A₀)).left) := by
    have h₁ : Smooth (A₀ ⊗ A₀).hom := by rw [Over.tensorObj_hom]; infer_instance
    have h₂ : IsProper (A₀ ⊗ A₀).hom := by rw [Over.tensorObj_hom]; infer_instance
    have h₃ : GeometricallyConnected (A₀ ⊗ A₀).hom := by
      rw [Over.tensorObj_hom]; exact GeometricallyConnected.comp _ _
    refine (T.lineBundle_trivial_iso_descend_field K₀ K i _ _ (A₀ ⊗ A₀).hom (c.A ⊗ c.A).hom φ₂ h₁ h₂ h₃ (isPullback_square hp.1 φ₂ sq)).2 _ _ hP₀
      (pull_isLB hP₀ _) ?_
    exact LBIso.trans (pull_isLB hP₀ _) c.isLB (pull_isLB (pull_isLB hP₀ _) _) hw.symm
      (LBIso.trans c.isLB (pull_isLB c.isLB _) (pull_isLB (pull_isLB hP₀ _) _) c.symm
        (lbIso_square c.isLB hP₀ hw (lift_square sq sq.2.symm sq.1.symm)))
  have diag : LBIso (c.P.pull (lift (𝟙 c.A) (𝟙 c.A)).left) ((P₀.pull (lift (𝟙 A₀) (𝟙 A₀)).left).pull φ) :=
    lbIso_square c.isLB hP₀ hw (lift_square sq idφ idφ)

  obtain ⟨ρ, hρ⟩ := exists_liftHom hp (𝟙_ _) (𝟙_ _) (spMap i)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  let lev : (Fin h ⊕ Fin h → ℤ) → (𝟙_ (Over (Sp K₀)) ⟶ A₀) := fun a => ∏ u, lev₀ u ^ a u
  have ρlev : ∀ a, ρ (lev a) = c.lev a := fun a => by
    rw [← prod_zpow_single c.lev c.lev_add a]
    refine (map_prod ρ _ _).trans (Finset.prod_congr rfl fun u _ => ?_)
    rw [map_zpow, (hρ _ _).2 (hlev u)]
  have hlev' : ∀ a, (c.lev a).left ≫ φ = spMap i ≫ (lev a).left := fun a => (hρ _ _).1 (ρlev a)
  have ρinj : Function.Injective ρ := fun x y e => by
    haveI := epi _ _ i
    exact Over.OverMorphism.ext ((cancel_epi (spMap i)).1
      (((hρ x _).1 rfl).symm.trans ((hρ y _).1 e.symm)))
  refine ⟨{ A := A₀, ab := ab, P := P₀, isLB := hP₀
            rig₁ := rig _ _ (lift_square sq one idφ) c.rig₁
            rig₂ := rig _ _ (lift_square sq idφ one) c.rig₂
            symm := symm, lev := lev
            lev_add := fun a b => ρinj (by rw [map_mul, ρlev, ρlev, ρlev, c.lev_add])
            lev_tors := fun a => ρinj (by rw [map_pow, ρlev, c.lev_tors, map_one])
            geom := ?_ }, φ, φ₂, hp, sq, hw, hlev'⟩
  intro k _ _ x β z hx hz
  obtain ⟨i', rfl⟩ : ∃ i' : K₀ →+* k, x = spMap i' := ⟨(Spec.preimage x).hom, (Spec.map_preimage x).symm⟩
  obtain ⟨Ω, _, _, j, j', hj⟩ := exists_algClosed_join_of_two_field_extensions K₀ K k i i'
  have e : spMap j' ≫ spMap i' = spMap j ≫ spMap i := by rw [← spMap_comp, ← spMap_comp, hj]
  obtain ⟨g₁, g₂, g₃⟩ := c.geom Ω (spMap j) (j'.comp β) (Units.map j'.toMonoidHom z)
    (by rw [hs, ← Category.assoc, ← e, Category.assoc, hx, spMap_comp]) (congrArg j' hz)
  obtain ⟨σ, hσ⟩ := exists_liftHom hp (Over.mk (spMap j)) (Over.mk (spMap i')) (spMap j') e
  have σinj : Function.Injective σ := fun x y e => by
    haveI := epi _ _ j'
    exact Over.OverMorphism.ext ((cancel_epi (spMap j')).1
      (((hσ x _).1 rfl).symm.trans ((hσ y _).1 e.symm)))
  have pt : ∀ a, (toUnit (Over.mk (spMap j)) ≫ c.lev a).left ≫ φ =
      spMap j' ≫ (toUnit (Over.mk (spMap i')) ≫ lev a).left := fun a => by
    change (spMap j ≫ (c.lev a).left) ≫ φ = spMap j' ≫ spMap i' ≫ (lev a).left
    rw [Category.assoc, hlev', reassoc_of% e]
  have σlev : ∀ a, σ (toUnit _ ≫ lev a) = toUnit _ ≫ c.lev a := fun a => (hσ _ _).2 (pt a)
  refine ⟨fun a => ?_, fun g hg => ?_, fun a b => ?_⟩
  · rw [← g₁ a, ← σlev, map_eq_one_iff σ σinj]
  · obtain ⟨a, ha⟩ := g₂ (σ g) (by rw [← map_pow, hg, map_one])
    exact ⟨a, σinj ((σlev a).trans ha)⟩
  · have hD := pull_isLB hP₀ (lift (𝟙 A₀) (𝟙 A₀)).left
    refine (T.weilPairing_fieldExtension_iff _ A₀ k Ω j' (spMap i') _ _ _ _ _ ab hD).1 ?_
    have H := (weilIs_grpPullback_of_comm _ _ A₀ c.A (spMap i) φ _ _ hD (pull_isLB c.isLB _) hp diag _ _ _ _
      (pushPt hφ _) (pushPt hφ _) _ rfl rfl).1 (g₃ a b)
    rw [map_zpow]
    exact weilIs_congr e.symm _ _ _ _ _ _ (pt a) (pt b) _ H
end GlobalTheory
