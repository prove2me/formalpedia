-- Prove2me | solution 1 for GlobalTheory.translDiff_gen_eq_one_of_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:36:45.886434+00:00
-- url     : https://prove2.me/submissions/911daaa9-a41d-4560-9dd3-b260bbf372cd

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_2a.hex_05.Thm_GlobalTheory_GenLimit_exists_gen_stage
import Theorems.hex_45.hex_b5.Thm_GlobalTheory_GenLimit_isPullback_whiskerRight
import Theorems.hex_23.hex_d6.Thm_GlobalTheory_GenLimit_compactSpace_tensor
import Theorems.hex_84.hex_94.Thm_GlobalTheory_GenLimit_quasiSeparatedSpace_tensor
import Theorems.hex_a0.hex_c7.Thm_GlobalTheory_GenLimit_gen_pull_of_gen
import Theorems.hex_36.hex_9a.Thm_GlobalTheory_GenLimit_gen_of_gen_pull
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GenLimit
namespace GlobalTheory
theorem _root_.solution : (∀ (A : Over (Sp ℂ)) [GrpObj A] (L : LB A.left), IsAbelianScheme A → L.IsLB → (∀ (R : Type) [CommRing R] [Algebra ℂ R], Algebra.FiniteType ℂ R → ∀ (x : Over.mk (spMap (algebraMap ℂ R)) ⟶ A), (∃ c : LB.Gen (Out.translDiff A L x), c.IsGen) → x = 1) → (∀ (R : Type) [CommRing R] [Algebra ℂ R], ∀ (x : Over.mk (spMap (algebraMap ℂ R)) ⟶ A), (∃ c : LB.Gen (Out.translDiff A L x), c.IsGen) → x = 1)) := by
  intro A _ L hA hL H R _ _ x hx
  classical
  have := hA.proper
  have := hA.smooth
  let F : Finset R ⥤ CommRingCat.{0} :=
    { obj s := .of (Algebra.adjoin ℂ (s : Set R))
      map {s t} h := CommRingCat.ofHom
        (Subalgebra.inclusion (Algebra.adjoin_mono (Finset.coe_subset.mpr h.le))).toRingHom }
  let cF : Cocone F :=
    { pt := .of R
      «ι» := { app s := CommRingCat.ofHom (Algebra.adjoin ℂ (s : Set R)).val.toRingHom } }
  have : ReflectsFilteredColimits (forget CommRingCat.{0}) :=
    ⟨fun _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms⟩
  have hcF : IsColimit cF := isColimitOfReflects (forget _)
    (Types.FilteredColimit.isColimitOf' _ _
      (fun x ↦ by
        let x' : R := x
        exact ⟨({x'} : Finset R), (⟨x', Algebra.subset_adjoin (by simp)⟩ :
          Algebra.adjoin ℂ (({x'} : Finset R) : Set R)), rfl⟩)
      (fun i x y hxy ↦ ⟨i, 𝟙 i, congrArg _ (Subtype.ext hxy)⟩))
  let G : (Finset R)ᵒᵖ ⥤ Scheme.{0} := F.op ⋙ Scheme.Spec
  let cG : Cone G := Scheme.Spec.mapCone cF.op
  have hcG : IsLimit cG := isLimitOfPreserves Scheme.Spec hcF.op
  let κ (s : (Finset R)ᵒᵖ) : G.obj s ⟶ Sp ℂ :=
    spMap (algebraMap ℂ (Algebra.adjoin ℂ (s.unop : Set R)))
  have hι {s t : (Finset R)ᵒᵖ} (f : s ⟶ t) : G.map f ≫ κ t = κ s := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  have hι' (s : (Finset R)ᵒᵖ) : cG.π.app s ≫ κ s = spMap (algebraMap ℂ R) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  let T₀ : Over (Sp ℂ) := Over.mk (spMap (algebraMap ℂ R))
  let T : (Finset R)ᵒᵖ ⥤ Over (Sp ℂ) :=
    { obj s := Over.mk (κ s)
      map f := Over.homMk (G.map f) (hι f)
      map_id s := Over.OverMorphism.ext (G.map_id s)
      map_comp f g := Over.OverMorphism.ext (G.map_comp f g) }
  let p (s : (Finset R)ᵒᵖ) : T₀ ⟶ T.obj s := Over.homMk (cG.π.app s) (hι' s)
  have hp {s t : (Finset R)ᵒᵖ} (f : s ⟶ t) : p s ≫ T.map f = p t :=
    Over.OverMorphism.ext (cG.w f)
  let D : (Finset R)ᵒᵖ ⥤ Scheme.{0} := T ⋙ tensorRight A ⋙ Over.forget _
  let α : D ⟶ G :=
    { app s := (fst (T.obj s) A).left
      naturality s t f := (isPullback_whiskerRight A (T.map f)).w }
  let cD : Cone D :=
    { pt := (T₀ ⊗ A).left
      π :=
        { app s := (p s ▷ A).left
          naturality s t f := (Category.id_comp _).trans (congrArg (fun q => q.left)
            (show p t ▷ A = p s ▷ A ≫ T.map f ▷ A by rw [← comp_whiskerRight, hp])) } }
  have hcD : IsLimit cD := isLimitOfIsPullbackOfIsConnected α cD cG
    { hom := (fst T₀ A).left, w s := (isPullback_whiskerRight A (p s)).w.symm }
    (fun s => isPullback_whiskerRight A (p s)) hcG
  have hG (s : (Finset R)ᵒᵖ) : IsAffine (G.obj s) := inferInstanceAs (IsAffine (Spec _))
  have hGa {s t : (Finset R)ᵒᵖ} (f : s ⟶ t) : IsAffineHom (G.map f) := inferInstance
  have {s t : (Finset R)ᵒᵖ} (f : s ⟶ t) : IsAffineHom (D.map f) :=
    MorphismProperty.of_isPullback (isPullback_whiskerRight A (T.map f)).flip (hGa f)
  have (s : (Finset R)ᵒᵖ) : CompactSpace (D.obj s) := compactSpace_tensor A (T.obj s) (hG s)
  have (s : (Finset R)ᵒᵖ) : QuasiSeparatedSpace (D.obj s) :=
    quasiSeparatedSpace_tensor A (T.obj s) (hG s)
  obtain ⟨i, y₀, hy₀, hy₁⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation G
    ({ app := κ, naturality := fun s t f => (hι f).trans (Category.comp_id _).symm } :
      G ⟶ (Functor.const _).obj (Sp ℂ)) A.hom cG hcG x.left
    (NatTrans.ext (funext fun s => (hι' s).trans (Over.w x).symm))
  let y : T.obj i ⟶ A := Over.homMk y₀ hy₁
  have hy : p i ≫ y = x := Over.OverMorphism.ext hy₀
  obtain ⟨j, f, hf⟩ := exists_gen_stage D cD hcD (i := i) (M := Out.translDiff A L y)
    (DVR.linComb_isLB L hL _ _) (gen_pull_of_gen A L (p i) y (hy.symm ▸ hx))
  have e := H (Algebra.adjoin ℂ (j.unop : Set R))
    (Algebra.FiniteType.adjoin_of_finite j.unop.finite_toSet) (T.map f ≫ y)
    (gen_of_gen_pull A L (T.map f) y hf)
  have e' : p j ≫ T.map f ≫ y = p j ≫ 1 := congrArg (p j ≫ ·) e
  rw [← Category.assoc, hp, hy, MonObj.comp_one] at e'
  exact e'
end GlobalTheory
