-- Prove2me | Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
-- name    : WeilConjectures_CurveTrace_TwistRootFinitePushPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:58:23.751233+00:00
-- url     : https://prove2.me/theorems/0b34895d-b40b-510d-b404-983f5e95883c
-- title:
--   Semilinear maps on pushed-forward Godement resolutions
-- statement:
--   `viaQ`: derived sections read on a resolution; for $f:Y\to X$ finite, automorphisms $a$, $b$ with $f\circ b=a\circ f$ and $v:b^{*}F\to H$: `semilinearResolutionMap`: the map $a^{*}f_*(\text{Godement resolution of }F)\to f_*(\text{Godement resolution of }H)$.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959): finite pushforward commutes with arbitrary base change, p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_13.hex_5c.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFinite
import Definitions.hex_5e.hex_b8.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSemilinear
import Definitions.hex_a1.hex_3d.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveCoefficient
import Definitions.hex_5a.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveSectionsSquare
import Definitions.hex_cd.hex_95.Def_WeilConjectures_CurveTrace_TwistRootPullbackComposition

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Semilinear maps on pushed-forward Godement resolutions -/

set_option Elab.async false

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace WeilConjectures.CurveTrace.Godement
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

/-- Derived sections read on a resolution with acyclic terms. -/
abbrev viaQ {Z : Scheme.{0}} {A : SmallEtaleAbelianSheaf Z} (K : CochainComplex.Plus (SmallEtaleAbelianSheaf Z))
    (s : DerivedResolution.singlePlus A ⟶ K) [QuasiIso s.hom]
    [IsIso ((CompactSupportModel.sectionsFunctor (X := Z)).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (SmallEtaleAbelianSheaf Z)).obj K))] :
    DerivedCategory.Plus.ι.obj (CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus A))) ≅
    DerivedCategory.Q.obj (((CompactSupportModel.sectionsFunctor (X := Z)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K.obj) :=
  DerivedCategory.Plus.ι.mapIso (DerivedResolution.viaResolutionPlusIso K s
    (CompactSupportModel.sectionsFunctor (X := Z))) ≪≫ (DerivedCategory.quotientCompQhIso Ab.{1}).app _

local instance injectivePlusSectionsUnit {Z : Scheme.{0}} (B : SmallEtaleAbelianSheaf Z) :
    IsIso ((CompactSupportModel.sectionsFunctor (X := Z)).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (SmallEtaleAbelianSheaf Z)).obj
        (DerivedResolution.injectivePlus (CompactSupportModel.resolution B)))) := by
  haveI (i : ℤ) : Injective ((DerivedResolution.injectivePlus (CompactSupportModel.resolution B)).obj.X i) := by
    change Injective ((CompactSupportModel.resolution B).cochainComplex.X i)
    infer_instance
  infer_instance

local instance normalizedPlusSectionsUnit {Z : Scheme.{0}} (B : SmallEtaleAbelianSheaf Z) :
    IsIso ((CompactSupportModel.sectionsFunctor (X := Z)).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (SmallEtaleAbelianSheaf Z)).obj (Normalized.plus Z B))) :=
  isIso_rightDerivedFunctorPlusUnit_preadditiveCoyoneda (integralSheaf Z) (Normalized.plus Z B) 0
    (Normalized.extended_acyclic Z B)

variable {X Y : Scheme.{0}} (u : X ⟶ Y) [IsIso u]

end WeilConjectures.CurveTrace.Godement

namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
  (a : Aut X) (b : Aut Y) (h : b.hom ≫ f = f ≫ a.hom)
  (F H : SmallEtaleAbelianSheaf Y) (v : (smallEtalePullback b.hom).obj F ⟶ H)

local instance finitePushAutIsoA : IsIso a.hom := a.isIso_hom
local instance finitePushAutIsoB : IsIso b.hom := b.isIso_hom

include h in

/-- The map of pushed-forward Godement resolutions induced by a semilinear coefficient map. -/
def semilinearResolutionMap :
    ((smallEtalePullback a.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj (pushedResolution f F).obj ⟶
      (pushedResolution f H).obj :=
  ((Functor.mapHomologicalComplexCompIso (Iso.refl (smallEtalePushforward f ⋙ smallEtalePullback a.hom))
      (ComplexShape.up ℤ)).app (Godement.Normalized.extended Y F)).inv ≫
    (NatTrans.mapHomologicalComplex (bcMap (finiteSemilinearSquare f a b h)) (ComplexShape.up ℤ)).app
      (Godement.Normalized.extended Y F) ≫
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (smallEtalePullback b.hom ⋙ smallEtalePushforward f))
      (ComplexShape.up ℤ)).app (Godement.Normalized.extended Y F)).hom ≫
    ((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (Godement.pulledBaseChange b.hom F ≫
        extendMap ((Godement.Normalized.complexFunctor Y).map v) ComplexShape.embeddingUpNat)

end WeilConjectures.CurveTrace.ParallelComponents.Comparison


