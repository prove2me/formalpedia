-- Prove2me | Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:34.854498+00:00
-- url     : https://prove2.me/theorems/bca20096-a5f0-5b4b-a849-1f8d73d3d6ed
-- title:
--   Change of coefficient ring for modules over a group ring
-- statement:
--   For a ring map $f:R\to S$ and a group $G$, extension and restriction of scalars between $R[G]$-modules and $S[G]$-modules, built through the equivalence with $R$-linear $G$-representations, form an adjunction (`scalarAdjunction`). Extension preserves projective objects; restriction preserves finite colimits.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.RepresentationTheory.Rep.Iso
import Definitions.hex_16.hex_ce.Def_WeilConjectures_CurveTrace_PerfectActionAdjunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Change of coefficient ring for modules over a group ring -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.GroupScalarChange

variable (R S : Type) [CommRing R] [CommRing S] (G : Type) [Monoid G]

def modulesToActions : ModuleCat.{1} (MonoidAlgebra R G) ≌ Action (ModuleCat.{1} R) G :=
  Rep.equivalenceModuleMonoidAlgebra.symm.trans (Rep.repIsoAction R G)

variable (f : R →+* S)

def extendScalars : ModuleCat.{1} (MonoidAlgebra R G) ⥤ ModuleCat.{1} (MonoidAlgebra S G) :=
  (modulesToActions R G).functor ⋙ (ModuleCat.extendScalars f).mapAction G ⋙
    (modulesToActions S G).inverse

def restrictScalars : ModuleCat.{1} (MonoidAlgebra S G) ⥤ ModuleCat.{1} (MonoidAlgebra R G) :=
  (modulesToActions S G).functor ⋙ (ModuleCat.restrictScalars f).mapAction G ⋙
    (modulesToActions R G).inverse

def scalarAdjunction : extendScalars R S G f ⊣ restrictScalars R S G f :=
  (modulesToActions R G).toAdjunction.comp
    ((actionAdjunction (ModuleCat.extendRestrictScalarsAdj f) G).comp
      (modulesToActions S G).symm.toAdjunction)

instance extendScalars_isLeftAdjoint : (extendScalars R S G f).IsLeftAdjoint :=
  (scalarAdjunction R S G f).isLeftAdjoint

instance restrictScalars_preservesFiniteColimits :
    PreservesFiniteColimits (restrictScalars R S G f) := by
  dsimp only [restrictScalars]
  infer_instance

instance extendScalars_preservesProjectives :
    (extendScalars R S G f).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (scalarAdjunction R S G f)

end WeilConjectures.CurveTrace.GroupScalarChange


