-- Prove2me | Definitions.hex_35.hex_b0.Def_WeilConjectures_TraceFormula_GlueCtfLineCompare
-- name    : WeilConjectures_TraceFormula_GlueCtfLineCompare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:23:09.253749+00:00
-- url     : https://prove2.me/theorems/35b053b1-2e10-53f8-b066-49d160c72a0d
-- title:
--   Comparing derived pushforward with and without coefficients
-- statement:
--   Here `Sheaves Y n` is the category of étale sheaves of $\mathbb Z/n$-modules on $Y$. For $f:Y\to X$:
--   - `PushAcyclic f`: sheaves acyclic for the free sheaves of base-changed étale objects; injective $\mathbb Z/n$-sheaves are push-acyclic, and push-acyclic resolutions compute $Rf_*$ (`isIso_pushUnit_of_pushAcyclic`).
--   - `RΛ` $=R(f_*)$ on $\mathbb Z/n$-sheaves; `forgetPlus`, `forgetCoefPushComplexIso`, `forgetRightDerivedInjIso`: forgetting coefficients commutes with $Rf_*$.
--   - `homologyDerivedPushSingleIso`: $H^q(Rf_*(G[0]))\cong R^qf_*G$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3f.hex_fc.Def_WeilConjectures_TraceFormula_GlueCtfClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Comparing derived pushforward with and without coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale ZeroObject Opposite
open CategoryTheory.Abelian
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Godement

variable {Y : Scheme.{0}}

theorem projective_fibre_freeSheaf (W : SmallEtaleSite Y) (x : Discrete Y) :
    Projective (((Godement.fibres Y).obj (freeSheaf (smallEtaleSiteTopology Y) W)).obj x) := by
  have : Projective (AddCommGrpCat.free.obj
      (ResolutionChart.fibreIndex W (Godement.point Y x.as))) :=
    AddCommGrpCat.adj.map_projective _ inferInstance
  exact Projective.of_iso (ResolutionChart.freeFibreIso W (Godement.point Y x.as)).symm this

end Godement

section PushAcyclic

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

/-- Sheaves acyclic for the free sheaves of base-changed étale objects. -/
def PushAcyclic : ObjectProperty (SmallEtaleAbelianSheaf Y) := fun G ↦
  ∀ V : SmallEtaleSite X,
    IsExtAcyclic (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G

theorem pushAcyclic_of_forget_injective (n : ℕ) (I : Sheaves Y n) [Injective I] :
    PushAcyclic f ((forgetFunctor Y n).obj I) := fun V ↦
  forget_injective_extAcyclic n _ (projective_fibre_freeSheaf _) I

theorem pushAcyclic_shortExact {T : ShortComplex (SmallEtaleAbelianSheaf Y)} (hT : T.ShortExact)
    (h₁ : PushAcyclic f T.X₁) : (T.map (smallEtalePushforward f)).ShortExact := by
  have : (smallEtalePushforward f).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction f).isRightAdjoint
  have := hT.mono_f
  refine
    { exact := hT.exact.map_of_mono_of_preservesKernel _ hT.mono_f inferInstance
      mono_f := Functor.map_mono (smallEtalePushforward f) T.f
      epi_g := ?_ }
  change Epi ((smallEtalePushforward f).map T.g)
  have : Sheaf.IsLocallySurjective ((smallEtalePushforward f).map T.g) := by
    refine Presheaf.isLocallySurjective_of_surjective (J := smallEtaleSiteTopology X) _
      fun V s ↦ ?_
    let W := (smallEtaleBaseChange f).obj V.unop
    let J := smallEtaleSiteTopology Y
    obtain ⟨y, hy⟩ := (h₁ V.unop).exists_comp_g hT ((homFreeSheafEquiv J W T.X₃).symm s)
    refine ⟨homFreeSheafEquiv J W T.X₂ y, ?_⟩
    have := homFreeSheafEquiv_comp (J := J) y T.g
    rw [hy, Equiv.apply_symm_apply] at this
    exact this.symm
  exact Sheaf.epi_of_isLocallySurjective _

theorem isIso_pushUnit_of_pushAcyclic [HasDerivedCategory (SmallEtaleAbelianSheaf Y)]
    [HasDerivedCategory (SmallEtaleAbelianSheaf X)]
    (K : CochainComplex.Plus (SmallEtaleAbelianSheaf Y)) (n₀ : ℤ) [K.obj.IsStrictlyGE n₀]
    (hK : ∀ q, PushAcyclic f (K.obj.X q)) :
    IsIso ((smallEtalePushforward f).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K)) := by
  have : (smallEtalePushforward f).Additive := Proj.pushforward_additive f
  obtain ⟨L, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n₀
  have : QuasiIso i.hom := (HomologicalComplex.mem_quasiIso_iff _).1 hi
  have : (((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj).IsStrictlyGE n₀ := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι _).mapHomologicalComplex _).obj L.obj) n₀
    infer_instance
  have : ∀ q, Injective (((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj.X q) :=
    fun q ↦ (L.obj.X q).2
  have : QuasiIso (((smallEtalePushforward f).mapHomologicalComplex _).map i.hom) :=
    CochainComplex.quasiIso_map_of_shortExact (PushAcyclic f)
      (fun _ h V ↦ IsExtAcyclic.of_isZero h)
      (fun T hT h₁ h₂ V ↦ IsExtAcyclic.X₃ hT (h₁ V) (h₂ V))
      (smallEtalePushforward f) (fun T hT h₁ ↦ pushAcyclic_shortExact f hT h₁)
      (fun A B e h V ↦ (h V).of_iso e) (fun A B hA hB V ↦ (hA V).biprod (hB V))
      i.hom n₀ hK (fun q V ↦ IsExtAcyclic.of_injective _)
  exact (smallEtalePushforward f).isIso_rightDerivedFunctorPlusUnit_app_quotient_obj i

end PushAcyclic

section Compare

variable (n : ℕ) [NeZero n] {X Y : Scheme.{0}} (f : Y ⟶ X)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The right derived pushforward on sheaves of `ℤ/n`-modules. -/
abbrev RΛ : DerivedCategory.Plus (Sheaves Y n) ⥤ DerivedCategory.Plus (Sheaves X n) :=
  (CoefficientFibre.coefficientPushforward n f).rightDerivedFunctorPlus

/-- A bounded-below complex of `ℤ/n`-sheaves as a complex of abelian sheaves. -/
abbrev forgetPlus (L : CochainComplex.Plus (Sheaves Y n)) :
    CochainComplex.Plus (SmallEtaleAbelianSheaf Y) :=
  (forgetFunctor Y n).mapCochainComplexPlus.obj L

/-- Forgetting coefficients commutes with termwise pushforward of complexes. -/
def forgetCoefPushComplexIso (K : CochainComplex (Sheaves Y n) ℤ) :
    ((forgetFunctor X n).mapHomologicalComplex _).obj
        (((CoefficientFibre.coefficientPushforward n f).mapHomologicalComplex _).obj K) ≅
      ((smallEtalePushforward f).mapHomologicalComplex _).obj
        (((forgetFunctor Y n).mapHomologicalComplex _).obj K) :=
  have : (smallEtalePushforward f).Additive := Proj.pushforward_additive f
  ((Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).app K) ≪≫
    (NatIso.mapHomologicalComplex (CoefficientFibre.coefficientPushforwardForgetIso n f)
      (ComplexShape.up ℤ)).app K ≪≫
    ((Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).app K).symm

/-- Forgetting coefficients commutes with derived pushforward on complexes of injectives. -/
def forgetRightDerivedInjIso (L : CochainComplex.Plus (Sheaves Y n))
    (hL : ∀ q, Injective (L.obj.X q)) :
    (forgetFunctor X n).mapDerivedCategory.obj
        (DerivedCategory.Plus.ι.obj ((RΛ n f).obj (DerivedCategory.Plus.Q.obj L))) ≅
      DerivedCategory.Plus.ι.obj ((Proj.derivedPush f).obj
        (DerivedCategory.Plus.Q.obj (forgetPlus n L))) :=
  have : (smallEtalePushforward f).Additive := Proj.pushforward_additive f
  let n₀ := L.2.choose
  have : L.obj.IsStrictlyGE n₀ := L.2.choose_spec
  have : (forgetPlus n L).obj.IsStrictlyGE n₀ := by
    change CochainComplex.IsStrictlyGE (((forgetFunctor Y n).mapHomologicalComplex _).obj L.obj) n₀
    infer_instance
  have : IsIso ((smallEtalePushforward f).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj (forgetPlus n L))) :=
    isIso_pushUnit_of_pushAcyclic f (forgetPlus n L) n₀ fun q ↦
      have := hL q
      pushAcyclic_of_forget_injective f n (L.obj.X q)
  (forgetFunctor X n).mapDerivedCategory.mapIso (Proj.injComplexIso _ L hL) ≪≫
    (forgetFunctor X n).mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso (forgetCoefPushComplexIso n f L.obj) ≪≫
    ((DerivedCategory.Plus.ι.mapIso
      (asIso ((smallEtalePushforward f).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient _).obj (forgetPlus n L)))).symm ≪≫
      (DerivedCategory.quotientCompQhIso _).app
        (((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (forgetPlus n L).obj))).symm

/-- `H^q(Rf_*(G[0])) ≅ R^q f_* G`. -/
def homologyDerivedPushSingleIso (G : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    (DerivedCategory.homologyFunctor _ (q : ℤ)).obj
        (DerivedCategory.Plus.ι.obj ((Proj.derivedPush f).obj (Proj.single G))) ≅
      (higherDirectImage f q).obj G :=
  let R := injectiveResolution G
  (DerivedCategory.homologyFunctor _ (q : ℤ)).mapIso
      (DerivedCategory.Plus.ι.mapIso (Proj.derivedPushIso f R) ≪≫
        Proj.plusQIso (Proj.pushPlus f (Proj.resPlus R))) ≪≫
    ModEll.homologyPushIso f R q

theorem isZero_homologyDerivedPushSingle_neg (G : SmallEtaleAbelianSheaf Y) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      (DerivedCategory.Plus.ι.obj ((Proj.derivedPush f).obj (Proj.single G)))) :=
  let R := injectiveResolution G
  (ModEll.isZero_homologyPush_neg f R i hi).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso
      (DerivedCategory.Plus.ι.mapIso (Proj.derivedPushIso f R) ≪≫
        Proj.plusQIso (Proj.pushPlus f (Proj.resPlus R))))

end Compare

end WeilConjectures.TraceFormula.Glue


