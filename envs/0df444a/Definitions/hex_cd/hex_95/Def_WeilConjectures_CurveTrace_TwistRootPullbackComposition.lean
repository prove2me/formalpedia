-- Prove2me | Definitions.hex_cd.hex_95.Def_WeilConjectures_CurveTrace_TwistRootPullbackComposition
-- name    : WeilConjectures_CurveTrace_TwistRootPullbackComposition
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:44:24.373304+00:00
-- url     : https://prove2.me/theorems/cd95caf9-ac29-5747-94ae-25f32ceb549a
-- title:
--   Godement resolutions under pullback along composite isomorphisms
-- statement:
--   For isomorphisms $g:W\to X$, $f:X\to Y$: `pulledBaseChange u F`: $u^{*}$ of the Godement resolution of $F$ mapped to that of $u^{*}F$; `pulledBaseChangeTwice`, `baseChangeTwiceNat`, `baseChangeCompNat`: base change along $f$ then $g$, or along $g\circ f$; `sectionsPullbackComplex`: on global sections; `twicePlus`, `compPlus`: the two bounded-below maps to be compared.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5a.hex_62.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullback
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_f4.hex_67.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap
import Definitions.hex_d0.hex_15.Def_WeilConjectures_CurveTrace_PerfectNormalizedStrictCoefficientNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Godement resolutions under pullback along composite isomorphisms -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {W X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (g : W ⟶ X) [IsIso g]

section Strict
variable {S T : Scheme.{0}} (u : S ⟶ T) [IsIso u]

/-- Pullback of the Godement resolution mapped to the Godement resolution of the pullback. -/
abbrev pulledBaseChange (F : SmallEtaleAbelianSheaf T) :
    ((smallEtalePullback u).mapHomologicalComplex (ComplexShape.up ℤ)).obj (Normalized.extended T F) ⟶
      Normalized.extended S ((smallEtalePullback u).obj F) :=
  (mapExtendIso (smallEtalePullback u) (Normalized.complex T F)).hom ≫
    extendMap (normalizedComplexBaseChange u F) ComplexShape.embeddingUpNat

end Strict

/-- Base change of Godement resolutions along two successive isomorphisms. -/
abbrev pulledBaseChangeTwice (F : SmallEtaleAbelianSheaf Y) :=
  (NatTrans.mapHomologicalComplex (smallEtalePullbackComp g f).hom (ComplexShape.up ℤ)).app
      (Normalized.extended Y F) ≫
    ((smallEtalePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).map (pulledBaseChange f F) ≫
    pulledBaseChange g ((smallEtalePullback f).obj F)

/-- The same on the `ℕ`-indexed complexes. -/
abbrev baseChangeTwiceNat (F : SmallEtaleAbelianSheaf Y) :=
  (NatTrans.mapHomologicalComplex (smallEtalePullbackComp g f).hom (ComplexShape.up ℕ)).app
      (Normalized.complex Y F) ≫
    ((smallEtalePullback g).mapHomologicalComplex (ComplexShape.up ℕ)).map (normalizedComplexBaseChange f F) ≫
    normalizedComplexBaseChange g ((smallEtalePullback f).obj F)

/-- Base change of Godement resolutions along a composite. -/
abbrev baseChangeCompNat (F : SmallEtaleAbelianSheaf Y) :=
  normalizedComplexBaseChange (g ≫ f) F ≫
    (Normalized.complexFunctor W).map ((smallEtalePullbackComp g f).hom.app F)

/-- Pullback of global sections of the Godement resolution along a composite. -/
abbrev sectionsPullbackComplex (F : SmallEtaleAbelianSheaf Y) :=
  (NatTrans.mapHomologicalComplex (sectionsPullback (g ≫ f)) (ComplexShape.up ℤ)).app
    (Normalized.extended Y F)

/-- The bounded-below map for two successive base changes. -/
abbrev twicePlus (F : SmallEtaleAbelianSheaf Y) : pulledNormalizedPlus (g ≫ f) F ⟶
    Normalized.plus W ((smallEtalePullback g).obj ((smallEtalePullback f).obj F)) :=
  ObjectProperty.homMk (extendMap (baseChangeTwiceNat f g F) ComplexShape.embeddingUpNat)

/-- The bounded-below map for the composite base change. -/
abbrev compPlus (F : SmallEtaleAbelianSheaf Y) : pulledNormalizedPlus (g ≫ f) F ⟶
    Normalized.plus W ((smallEtalePullback g).obj ((smallEtalePullback f).obj F)) :=
  ObjectProperty.homMk (extendMap (baseChangeCompNat f g F) ComplexShape.embeddingUpNat)

end WeilConjectures.CurveTrace.Godement


