-- Prove2me | Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomDerived
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:00:35.828+00:00
-- url     : https://prove2.me/theorems/a8701b9d-8f84-50ab-961d-f1f6bd46c25d
-- title:
--   Cohomology of equivariant homomorphism sheaves via the group complex
-- statement:
--   For the sheaf of $G$-equivariant homomorphisms from $(M,\sigma)$ to a sheaf $A$ with $G$-action:
--   - `extendedResolution`, `resolutionPlus`, `augmentationPlus`: its Godement resolution as a bounded-below complex with augmentation; its terms are acyclic.
--   - `globalHomSections`: global sections of that resolution; `usualDerivedIso`: derived global sections of any sheaf through the chosen resolution.
--   - `globalHomDerivedIso`, `globalHomCohomologyEquiv`: when the stalks are injective $\mathbb Z/n[G]$-modules, the cohomology of `globalHomSections` is $H^q$ of the sheaf.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f0.hex_bd.Def_WeilConjectures_CurveTrace_PerfectConstructibleOpen
import Definitions.hex_67.hex_7d.Def_WeilConjectures_CurveTrace_PerfectFiniteHomConstructible
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of equivariant homomorphism sheaves via the group complex -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex Abelian

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {G M : Type} [Monoid G] [Finite G]
  [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)
  (A : Action (SmallEtaleAbelianSheaf X) G)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- The Godement resolution extended to a `ℤ`-indexed complex. -/
abbrev extendedResolution := (resolution σ A).extend ComplexShape.embeddingUpNat
/-- The resolution as a bounded-below complex. -/
abbrev resolutionPlus : CochainComplex.Plus (SmallEtaleAbelianSheaf X) :=
  ⟨extendedResolution σ A, 0, inferInstance⟩

/-- The augmentation from the sheaf to its resolution. -/
def augmentationPlus : DerivedResolution.singlePlus ((functor σ).obj A) ⟶ resolutionPlus σ A :=
  ObjectProperty.homMk
    ((extendSingleIso ComplexShape.embeddingUpNat ((functor σ).obj A) 0 (0 : ℤ) rfl).inv ≫
      extendMap (augmentation σ A) ComplexShape.embeddingUpNat)

theorem extendedResolution_acyclic (q : ℤ) :
    IsExtAcyclic (Godement.integralSheaf X) ((extendedResolution σ A).X q) := by
  cases q with
  | ofNat q =>
    exact (resolution_term_acyclic σ A q).of_iso
      ((resolution σ A).extendXIso ComplexShape.embeddingUpNat (by simp)).symm
  | negSucc q =>
    exact IsExtAcyclic.of_isZero
      (CochainComplex.isZero_of_isStrictlyGE (extendedResolution σ A) 0 _ (by omega))

/-- Global sections of the resolution of the equivariant homomorphism sheaf. -/
abbrev globalHomSections :=
  ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (extendedResolution σ A)

/-- Derived global sections computed through the chosen resolution. -/
def usualDerivedIso (F : SmallEtaleAbelianSheaf X) :
    DerivedCategory.Plus.ι.obj (CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus F))) ≅
        DerivedCategory.Q.obj (CompactSupportModel.globalComplex F) :=
  DerivedResolution.resolutionIso (CompactSupportModel.resolution F) CompactSupportModel.sectionsFunctor ≪≫
    DerivedCategory.Q.mapIso
      (CompactSupportModel.homSingleIso _ (CompactSupportModel.resolution F).cochainComplex).symm

variable (n : ℕ) (hA : n • 𝟙 A.V = 0) [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : X, Injective (TorsionActions.throughModule (sf (Godement.point X x)) n A.V hA A.ρ))

/-- Derived global sections of the equivariant homomorphism sheaf as its global complex. -/
def globalHomDerivedIso :
    DerivedCategory.Plus.ι.obj (CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus ((functor σ).obj A)))) ≅
        DerivedCategory.Q.obj (globalHomSections σ A) := by
  let S := CompactSupportModel.sectionsFunctor (X := X)
  let L := resolutionPlus σ A
  let s := augmentationPlus σ A
  have : QuasiIso (augmentation σ A) := augmentation_quasiIso σ A n hA hi
  have : QuasiIso s.hom := by
    change QuasiIso ((extendSingleIso ComplexShape.embeddingUpNat ((functor σ).obj A) 0 (0 : ℤ) rfl).inv ≫
      extendMap (augmentation σ A) ComplexShape.embeddingUpNat)
    infer_instance
  have hs : HomotopyCategory.Plus.quasiIso _
      ((HomotopyCategory.Plus.quotient _).map s) :=
    HomotopyCategory.Plus.quotient_map_mem_quasiIso s
  have : IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map s)) :=
    Localization.inverts _ (HomotopyCategory.Plus.quasiIso _) _ hs
  let e := asIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map s))
  have : IsIso (S.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj L)) :=
    isIso_rightDerivedFunctorPlusUnit_preadditiveCoyoneda (Godement.integralSheaf X) L 0
      (extendedResolution_acyclic σ A)
  exact DerivedCategory.Plus.ι.mapIso
      (S.rightDerivedFunctorPlus.mapIso e ≪≫
        (asIso (S.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient _).obj L))).symm) ≪≫
    (DerivedCategory.quotientCompQhIso Ab.{1}).app (globalHomSections σ A)

/-- Cohomology of the global complex as étale cohomology. -/
def globalHomCohomologyEquiv (q : ℕ) :
    (globalHomSections σ A).homology (q : ℤ) ≃+ ((functor σ).obj A).H q :=
  (((DerivedCategory.homologyFunctorFactors Ab.{1} (q : ℤ)).app (globalHomSections σ A)).symm ≪≫
    (DerivedCategory.homologyFunctor Ab.{1} (q : ℤ)).mapIso
      ((globalHomDerivedIso σ A n hA hi).symm ≪≫ usualDerivedIso ((functor σ).obj A)) ≪≫
    (DerivedCategory.homologyFunctorFactors Ab.{1} (q : ℤ)).app
      (CompactSupportModel.globalComplex ((functor σ).obj A))).addCommGroupIsoToAddEquiv.trans
        (CompactSupportModel.globalCohomologyEquiv ((functor σ).obj A) q)

variable [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (hconstruct : IsConstructibleTorsion A.V) (hn : (n : k) ≠ 0)

end WeilConjectures.CurveTrace.FiniteHom


