-- Prove2me | Definitions.hex_6a.hex_58.Def_WeilConjectures_CurveTrace_PerfectGlobalModuleHomComparison
-- name    : WeilConjectures_CurveTrace_PerfectGlobalModuleHomComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:44:06.06796+00:00
-- url     : https://prove2.me/theorems/6a58d1c3-c27a-5686-81c4-011a432add0e
-- title:
--   Global sections of the resolution and linear maps into the group complex
-- statement:
--   `groupNat`: the normalized group complex indexed by $\mathbb N$; `coefficientsActionIso`, `coefficientsActionComplexIso`: global sections of the equivariant Godement resolution are its terms as group-ring modules; `globalModuleHomNatIso`, `globalModuleHomIso`: for a finite $\mathbb Z/n[G]$-module $P$, global sections of the resolution of $\operatorname{Hom}_G(P,A)$ are $\operatorname{Hom}_{\mathbb Z/n[G]}(P,-)$ of the group complex.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cd.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModuleNaturality
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of the resolution and linear maps into the group complex -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {G : Type} [Monoid G] [Finite G]
  (A : Action (SmallEtaleAbelianSheaf X) G) (n : ℕ) (hA : n • 𝟙 A.V = 0)

/-- The normalized group complex indexed by natural numbers. -/
abbrev groupNat := Godement.Normalized.groupComplexNat X A.V n hA A.ρ

/-- Global sections of a resolution term as a group-ring module. -/
def coefficientsActionIso (q : ℕ) :
    ((CompactSupportModel.sectionsFunctor (X := X)).mapAction G).obj ((actionResolution A).X q) ≅
      (moduleActionFunctor n G).obj ((groupNat A n hA).X q) := by
  let B := ((Godement.Normalized.natSectionsFunctor X).obj A.V).X q
  let hB := Godement.Normalized.natTermKilled X A.V n hA q
  let κ := TorsionActions.complexActionAt ((Godement.Normalized.natSectionsFunctor X).obj A.V)
    (Godement.Normalized.natAction X A.V A.ρ) q
  exact (Action.mkIso (M := ((CompactSupportModel.sectionsFunctor (X := X)).mapAction G).obj
      ((actionResolution A).X q)) (N := (⟨B, κ⟩ : Action Ab.{1} G)) (Iso.refl _) (fun _ => by rfl)) ≪≫
    (torsionActionIso n G B hB κ).symm

/-- Global sections of the resolution as the group complex. -/
def coefficientsActionComplexIso :
    ((((CompactSupportModel.sectionsFunctor (X := X)).mapAction G).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (actionResolution A)) ≅
        (((moduleActionFunctor n G).mapHomologicalComplex (ComplexShape.up ℕ)).obj (groupNat A n hA)) :=
  HomologicalComplex.Hom.isoOfComponents (coefficientsActionIso A n hA) (by
    intro i j _
    apply Action.hom_ext
    apply AddCommGrpCat.ext
    intro x
    rfl)

variable (P : ModuleCat.{0} (MonoidAlgebra (ZMod n) G)) [Finite P]

/-- Global sections of the Hom resolution as linear maps into the group complex. -/
def globalModuleHomNatIso :
    (((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (resolution (moduleAction n G P) A)) ≅
        (((moduleLinearHom P).mapHomologicalComplex (ComplexShape.up ℕ)).obj (groupNat A n hA)) :=
  (Functor.mapHomologicalComplexCompIso
    (comparisonNatIso (moduleAction n G P) CompactSupportModel.sectionsFunctor)
      (ComplexShape.up ℕ)).app (actionResolution A) ≪≫
    ((functor (C := Ab.{1}) (moduleAction n G P)).mapHomologicalComplex (ComplexShape.up ℕ)).mapIso
      (coefficientsActionComplexIso A n hA) ≪≫
    (Functor.mapHomologicalComplexCompIso (moduleHomNatIso n G P) (ComplexShape.up ℕ)).app (groupNat A n hA)

/-- The same identification for `ℤ`-indexed complexes. -/
def globalModuleHomIso :
    (((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((resolution (moduleAction n G P) A).extend ComplexShape.embeddingUpNat)) ≅
        (((moduleLinearHom P).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Godement.Normalized.groupComplex X A.V n hA A.ρ)) :=
  mapExtendIso CompactSupportModel.sectionsFunctor (resolution (moduleAction n G P) A) ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor Ab.{1}).mapIso (globalModuleHomNatIso A n hA P) ≪≫
      (mapExtendIso (moduleLinearHom P) (groupNat A n hA)).symm

end WeilConjectures.CurveTrace.FiniteHom


