-- Prove2me | Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
-- name    : WeilConjectures_CurveTrace_PerfectNormalizedDerived
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:39:14.800647+00:00
-- url     : https://prove2.me/theorems/45e30852-dc95-5915-82a1-fbc265c722f4
-- title:
--   The Godement resolution computes derived global sections
-- statement:
--   `extended`, `plus`: the normalized Godement resolution of $F$ extended to $\mathbb Z$, as a bounded-below complex with acyclic terms; `augmentationPlus`: its augmentation, a quasi-isomorphism (instance); `sections`: its global sections; `derivedGlobalSectionsIso`: $R\Gamma(X,F)$ is the complex of global sections of the Godement resolution.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement resolution computes derived global sections -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open HomologicalComplex Abelian

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{0}) (F : SmallEtaleAbelianSheaf X)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- The Godement resolution extended to a `ℤ`-indexed complex. -/
abbrev extended := (complex X F).extend ComplexShape.embeddingUpNat

/-- The Godement resolution as a bounded-below complex. -/
abbrev plus : CochainComplex.Plus (SmallEtaleAbelianSheaf X) :=
  ⟨extended X F, 0, inferInstance⟩

/-- The augmentation of the bounded-below Godement resolution. -/
def augmentationPlus : DerivedResolution.singlePlus F ⟶ plus X F :=
  ObjectProperty.homMk
    ((extendSingleIso ComplexShape.embeddingUpNat F 0 (0 : ℤ) rfl).inv ≫
      extendMap (augmentation X F) ComplexShape.embeddingUpNat)

/-- The bounded-below augmentation is a quasi-isomorphism. Registered as an instance. -/
instance augmentationPlus_quasiIso : QuasiIso (augmentationPlus X F).hom := by
  change QuasiIso ((extendSingleIso ComplexShape.embeddingUpNat F 0 (0 : ℤ) rfl).inv ≫
    extendMap (augmentation X F) ComplexShape.embeddingUpNat)
  infer_instance

theorem extended_acyclic (q : ℤ) :
    IsExtAcyclic (integralSheaf X) ((extended X F).X q) := by
  cases q with
  | ofNat q =>
    exact (term_acyclic X F q).of_iso
      ((complex X F).extendXIso ComplexShape.embeddingUpNat (by simp)).symm
  | negSucc q =>
    exact IsExtAcyclic.of_isZero
      (CochainComplex.isZero_of_isStrictlyGE (extended X F) 0 _ (by omega))

/-- Global sections of the extended Godement resolution. -/
abbrev sections :=
  ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (extended X F)

/-- Derived global sections computed by the Godement resolution. -/
def derivedGlobalSectionsIso :
    DerivedCategory.Plus.ι.obj (CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus F))) ≅
        DerivedCategory.Q.obj (sections X F) := by
  let S := CompactSupportModel.sectionsFunctor (X := X)
  let L := plus X F
  let s := augmentationPlus X F
  have hs : HomotopyCategory.Plus.quasiIso _
      ((HomotopyCategory.Plus.quotient _).map s) :=
    HomotopyCategory.Plus.quotient_map_mem_quasiIso s
  have : IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map s)) :=
    Localization.inverts _ (HomotopyCategory.Plus.quasiIso _) _ hs
  let e := asIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map s))
  have : IsIso (S.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj L)) :=
    isIso_rightDerivedFunctorPlusUnit_preadditiveCoyoneda (integralSheaf X) L 0
      (extended_acyclic X F)
  exact DerivedCategory.Plus.ι.mapIso
      (S.rightDerivedFunctorPlus.mapIso e ≪≫
        (asIso (S.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient _).obj L))).symm) ≪≫
    (DerivedCategory.quotientCompQhIso Ab.{1}).app (sections X F)

end WeilConjectures.CurveTrace.Godement.Normalized


