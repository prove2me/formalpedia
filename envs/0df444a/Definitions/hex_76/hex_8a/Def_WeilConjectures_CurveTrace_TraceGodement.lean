-- Prove2me | Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
-- name    : WeilConjectures_CurveTrace_TraceGodement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:42:33.715276+00:00
-- url     : https://prove2.me/theorems/768ae750-6cff-518a-bf20-c09989083043
-- title:
--   Godement resolutions of $\mathbb Z/n$-module sheaves and Frobenius
-- statement:
--   - `godementCat`, `godementNative`, `godementPlus`: the Godement resolution of a sheaf $S$ of $\mathbb Z/n$-modules, in degrees $\ge0$ (instance); `godementUnitAb`, `godementUnit`: its augmentation, a quasi-isomorphism (instance); its terms are acyclic, so it computes derived global sections (instance); `godementViaIso`: the resulting identification.
--   - `acyclicVia`: derived global sections read on an acyclic representative.
--   - For an automorphism $\sigma$: `pullForgetHC`; for $\beta:\sigma^{*}S\to S$, `betaAb`, `godementPullAb`, `godementPull`: the induced map on Godement resolutions; `singlePullIso`, `singleBeta`: on single complexes; $\sigma^{*}$ of the Godement resolution still computes derived sections (instance).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_37.hex_9c.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeAcyclicUnit
import Definitions.hex_1a.hex_09.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBicomplex
import Definitions.hex_7b.hex_da.Def_WeilConjectures_CurveTrace_PerfectHomotopyPullbackFactors
import Definitions.hex_5d.hex_29.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactPlusComplex
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Godement resolutions of $\mathbb Z/n$-module sheaves and Frobenius -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Godement

variable (n : ℕ) {Y : Scheme.{0}}

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- The Godement resolution of a `ZMod n`-module sheaf as a complex killed by `n`. -/
def godementCat (S : Sheaves Y n) : CoefficientComplex.Category Y n :=
  ⟨Godement.Normalized.extended Y ((forgetFunctor Y n).obj S),
    TorsionActions.mapKilled (normalizedSheafFunctor Y) n _ (forget_killed Y n S)⟩

/-- The Godement resolution as a complex of `ZMod n`-module sheaves. -/
def godementNative (S : Sheaves Y n) : CochainComplex (Sheaves Y n) ℤ :=
  liftComplex Y n (godementCat n S)

/-- The Godement resolution lies in nonnegative degrees. Registered as an instance. -/
instance godementNative_strictlyGE (S : Sheaves Y n) : (godementNative n S).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  have hz := CochainComplex.isZero_of_isStrictlyGE
    (Godement.Normalized.extended Y ((forgetFunctor Y n).obj S)) 0 q hq
  rw [IsZero.iff_id_eq_zero]
  apply (forgetFunctor Y n).map_injective
  rw [(forgetFunctor Y n).map_id, (forgetFunctor Y n).map_zero]
  exact hz.eq_of_src _ _

/-- The Godement resolution as a bounded-below complex. -/
def godementPlus (S : Sheaves Y n) : CochainComplex.Plus (Sheaves Y n) :=
  ⟨godementNative n S, 0, inferInstance⟩

/-- The augmentation on underlying abelian sheaves. -/
def godementUnitAb (S : Sheaves Y n) :
    ((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor (Sheaves Y n) 0).obj S) ⟶
      ((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).obj (godementNative n S) :=
  (HomologicalComplex.singleMapHomologicalComplex (forgetFunctor Y n) (ComplexShape.up ℤ) 0).hom.app S ≫
    (Godement.Normalized.augmentationPlus Y ((forgetFunctor Y n).obj S)).hom ≫
      (liftComplexForgetIso Y n (godementCat n S)).inv

/-- The augmentation of the Godement resolution. -/
def godementUnit (S : Sheaves Y n) : DerivedResolution.singlePlus S ⟶ godementPlus n S :=
  ObjectProperty.homMk (((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).preimage
    (godementUnitAb n S))

lemma godementUnit_forget (S : Sheaves Y n) :
    ((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).map (godementUnit n S).hom =
      godementUnitAb n S :=
  ((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).map_preimage _

/-- The augmentation is a quasi-isomorphism. Registered as an instance. -/
instance godementUnit_quasiIso (S : Sheaves Y n) : QuasiIso (godementUnit n S).hom := by
  rw [← forget_quasiIso_iff Y n, godementUnit_forget]
  unfold godementUnitAb
  infer_instance

lemma godement_acyclic (S : Sheaves Y n) (q : ℤ) :
    IsExtAcyclic (Godement.integralSheaf Y) ((forgetFunctor Y n).obj ((godementPlus n S).obj.X q)) :=
  Godement.Normalized.extended_acyclic Y ((forgetFunctor Y n).obj S) q

/-- The Godement resolution computes derived global sections. Registered as an instance. -/
instance godement_unit_isIso (S : Sheaves Y n) :
    IsIso ((nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj (godementPlus n S))) :=
  letI : (godementPlus n S).obj.IsStrictlyGE 0 := godementNative_strictlyGE n S
  nativeSections_unit_isIso_of_underlying_acyclic Y n (godementPlus n S) 0 (godement_acyclic n S)

/-- Derived global sections identified through the Godement resolution. -/
def godementViaIso (S : Sheaves Y n) :=
  DerivedResolution.viaResolutionPlusIso (godementPlus n S) (godementUnit n S) (nativeSections Y n)

end Godement

section FrobeniusGeneric

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {Γ : C ⥤ D} {P : C ⥤ C} [Γ.Additive] [P.Additive] (α : Γ ⟶ P ⋙ Γ)
  {RΓ : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
  (u : Γ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ RΓ)
  {E : DerivedCategory.Plus C ⥤ DerivedCategory.Plus C}
  (φ : P.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ E)
  (N : RΓ ⟶ E ⋙ RΓ)

end FrobeniusGeneric

section Frobenius

variable (n : ℕ) {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Derived global sections read on an acyclic representative. -/
def acyclicVia {A : DerivedCategory.Plus (Sheaves Y n)} {K : CochainComplex.Plus (Sheaves Y n)}
    (r : A ≅ DerivedCategory.Plus.Q.obj K)
    [IsIso ((nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K))] :
    (nativeDerivedGlobalSections Y n).obj A ≅
      DerivedCategory.Plus.Qh.obj ((nativeSections Y n).mapHomotopyCategoryPlus.obj
        ((HomotopyCategory.Plus.quotient _).obj K)) :=
  (nativeDerivedGlobalSections Y n).mapIso r ≪≫
    (asIso ((nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K))).symm

end Frobenius

section Pull

variable (n : ℕ) {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

/-- Pullback of complexes commutes with forgetting the module structure. -/
def pullForgetHC (K : CochainComplex (Sheaves Y n) ℤ) :
    ((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((coefficientPullback n σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      ((smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun q ↦ (coefficientPullbackForgetIso n σ).app (K.X q))
    fun i j _ ↦ ((coefficientPullbackForgetIso n σ).hom.naturality (K.d i j)).symm

lemma pullForgetHC_naturality {K L : CochainComplex (Sheaves Y n) ℤ} (u : K ⟶ L) :
    ((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((coefficientPullback n σ).mapHomologicalComplex (ComplexShape.up ℤ)).map u) ≫
      (pullForgetHC n σ L).hom =
    (pullForgetHC n σ K).hom ≫ ((smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).map u) := by
  ext q : 1
  exact (coefficientPullbackForgetIso n σ).hom.naturality (u.f q)

variable {S : Sheaves Y n} (β : (coefficientPullback n σ).obj S ⟶ S)

/-- A Frobenius-type map on the underlying abelian sheaf. -/
def betaAb : (smallEtalePullback σ).obj ((forgetFunctor Y n).obj S) ⟶ (forgetFunctor Y n).obj S :=
  (coefficientPullbackForgetIso n σ).inv.app S ≫ (forgetFunctor Y n).map β

/-- The induced map on Godement resolutions, on underlying abelian sheaves. -/
def godementPullAb :
    ((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((coefficientPullback n σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj (godementNative n S)) ⟶
      ((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).obj (godementNative n S) :=
  (pullForgetHC n σ (godementNative n S)).hom ≫
    ((smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (liftComplexForgetIso Y n (godementCat n S)).hom ≫
    (mapExtendIso (smallEtalePullback σ) (Godement.Normalized.complex Y ((forgetFunctor Y n).obj S))).hom ≫
    extendMap (Godement.normalizedComplexBaseChange σ ((forgetFunctor Y n).obj S))
      ComplexShape.embeddingUpNat ≫
    extendMap ((Godement.Normalized.complexFunctor Y).map (betaAb n σ β)) ComplexShape.embeddingUpNat ≫
    (liftComplexForgetIso Y n (godementCat n S)).inv

/-- The map induced on Godement resolutions by a Frobenius-type map. -/
def godementPull :
    (coefficientPullback n σ).mapCochainComplexPlus.obj (godementPlus n S) ⟶ godementPlus n S :=
  ObjectProperty.homMk (((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).preimage
    (godementPullAb n σ β))

end Pull

universe w in
lemma isExtAcyclic_of_iso {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜] {T G G' : 𝒜}
    (e : G ≅ G') (h : IsExtAcyclic T G) : IsExtAcyclic T G' := by
  intro q
  refine ⟨fun x y ↦ ?_⟩
  have hx : ∀ z : Ext T G' (q + 1),
      z = (z.comp (Ext.mk₀ e.inv) (add_zero _)).comp (Ext.mk₀ e.hom) (add_zero _) := fun z ↦ by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]
  rw [hx x, hx y, (h q).elim (x.comp _ _) (y.comp _ _)]

section FrobGodement

variable (n : ℕ) {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable {S : Sheaves Y n} (β : (coefficientPullback n σ).obj S ⟶ S)

/-- Pullback of a single complex. -/
def singlePullIso : (coefficientPullback n σ).mapCochainComplexPlus.obj (DerivedResolution.singlePlus S) ≅
    DerivedResolution.singlePlus ((coefficientPullback n σ).obj S) :=
  ObjectProperty.isoMk _
    ((HomologicalComplex.singleMapHomologicalComplex (coefficientPullback n σ) (ComplexShape.up ℤ) 0).app S)

/-- The Frobenius-type map on single complexes. -/
def singleBeta : DerivedResolution.singlePlus ((coefficientPullback n σ).obj S) ⟶
    DerivedResolution.singlePlus S :=
  ObjectProperty.homMk ((HomologicalComplex.single (Sheaves Y n) (ComplexShape.up ℤ) 0).map β)

/-- The pulled-back Godement resolution computes derived sections. Registered as an instance. -/
instance godementPull_unit_isIso :
    IsIso ((nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj
        ((coefficientPullback n σ).mapCochainComplexPlus.obj (godementPlus n S)))) := by
  letI : ((coefficientPullback n σ).mapCochainComplexPlus.obj (godementPlus n S)).obj.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro q hq
    exact (coefficientPullback n σ).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (godementNative n S) 0 q hq)
  refine nativeSections_unit_isIso_of_underlying_acyclic Y n _ 0 fun q ↦ ?_
  exact isExtAcyclic_of_iso ((coefficientPullbackForgetIso n σ).app _).symm
    (Godement.pullback_extAcyclic σ (godement_acyclic n S q))

end FrobGodement

end WeilConjectures.CurveTrace.Trace


