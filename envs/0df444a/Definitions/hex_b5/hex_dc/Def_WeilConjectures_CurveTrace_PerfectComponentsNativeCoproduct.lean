-- Prove2me | Definitions.hex_b5.hex_dc.Def_WeilConjectures_CurveTrace_PerfectComponentsNativeCoproduct
-- name    : WeilConjectures_CurveTrace_PerfectComponentsNativeCoproduct
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:44:07.108075+00:00
-- url     : https://prove2.me/theorems/b5dc18b3-d5f2-59a9-89b3-86dd3104dd01
-- title:
--   Derived global sections are additive over components
-- statement:
--   `singlePlusFunctor`, `nativeFunctor`: $F\mapsto R\Gamma(X,F)$ in $D(\mathrm{Ab})$; `normalizedFunctor`: the same through Godement resolutions, additive (instances); `nativeNormalizedIso`: the two agree, so `nativeFunctor` is additive (instance); `constantCompactSupportNativeIso`: $R\Gamma(X,j_!p_*\underline A)\cong\bigoplus_iR\Gamma$ of the component contributions.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cb.hex_ec.Def_WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
import Definitions.hex_d0.hex_15.Def_WeilConjectures_CurveTrace_PerfectNormalizedStrictCoefficientNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived global sections are additive over components -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Coproduct

variable (X : Scheme.{0})
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Sheaves as single bounded-below complexes, functorially. -/
def singlePlusFunctor : SmallEtaleAbelianSheaf X ⥤ CochainComplex.Plus (SmallEtaleAbelianSheaf X) where
  obj := DerivedResolution.singlePlus
  map := Godement.Normalized.singleCoefficientMap X
  map_id F := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor (SmallEtaleAbelianSheaf X) 0).map_id F
  map_comp a b := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor (SmallEtaleAbelianSheaf X) 0).map_comp a b

/-- Derived global sections as a functor to the derived category of abelian groups. -/
def nativeFunctor : SmallEtaleAbelianSheaf X ⥤ DerivedCategory Ab.{1} :=
  singlePlusFunctor X ⋙ DerivedCategory.Plus.Q ⋙
    CompactSupportModel.derivedGlobalSections ⋙ DerivedCategory.Plus.ι

local instance normalizedFunctor_additive : (Godement.Normalized.complexFunctor X).Additive where
  map_add := by
    intro F H a b
    ext q : 1
    exact (Godement.Normalized.termFunctor X q).map_add

/-- Derived global sections through Godement resolutions. -/
def normalizedFunctor : SmallEtaleAbelianSheaf X ⥤ DerivedCategory Ab.{1} :=
  Godement.Normalized.complexFunctor X ⋙
    ComplexShape.embeddingUpNat.extendFunctor (SmallEtaleAbelianSheaf X) ⋙
      CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- The Godement description of derived global sections is additive. Registered as an instance. -/
instance normalizedFunctor_additive' : (normalizedFunctor X).Additive := by
  dsimp only [normalizedFunctor]
  infer_instance

/-- The two descriptions of derived global sections agree. -/
def nativeNormalizedIso : nativeFunctor X ≅ normalizedFunctor X :=
  NatIso.ofComponents (Godement.Normalized.derivedGlobalSectionsIso X) (fun a =>
    Godement.Normalized.derivedGlobalSectionsIso_coefficient X a)

/-- Derived global sections are additive. Registered as an instance. -/
instance nativeFunctor_additive : (nativeFunctor X).Additive :=
  Functor.additive_of_iso (nativeNormalizedIso X).symm

variable {U Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
  (p : Y ⟶ U) [IsFinite p] [IsNoetherian Y]

/-- Derived global sections of `j_! p_* A` as a direct sum over components. -/
def constantCompactSupportNativeIso (A : Ab.{1}) :
    (nativeFunctor X).obj ((supportFunctor j p).obj (const Y A)) ≅
      ⨁ (fun i : Index Y => (nativeFunctor X).obj (constantComponentSupport j p A i)) :=
  (nativeFunctor X).mapIso (constantCompactSupportSheafIso j p A) ≪≫
    (nativeFunctor X).mapBiproduct _

end WeilConjectures.CurveTrace.ParallelComponents.Coproduct


