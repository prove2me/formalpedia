-- Prove2me | Definitions.hex_bd.hex_62.Def_WeilConjectures_TraceFormula_AdditivityNaturalLES
-- name    : WeilConjectures_TraceFormula_AdditivityNaturalLES
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:25.725414+00:00
-- url     : https://prove2.me/theorems/bd6243fc-2fde-5b11-b84a-c2657110dbe0
-- title:
--   Distinguished triangles of short exact sequences in bounded-below derived categories
-- statement:
--   For a short exact sequence $S$ of complexes strictly $\ge n$ in an abelian category:
--   - `sesδ`, `sesTriangle`: the connecting morphism and the distinguished triangle in $D^+$;
--   - `sesTriangleIso`: it agrees with Mathlib's triangle of a short exact sequence in the full derived category;
--   - `rfSesTriangle`: its image under a right derived functor $RF$ (via `rfMapTriangle`). The file also proves the naturality of these triangles in morphisms of short exact sequences.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ba.hex_15.Def_WeilConjectures_TraceFormula_AdditivityNaturalShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Distinguished triangles of short exact sequences in bounded-below derived categories -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.TraceFormula.Proj

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

section SES

variable {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (n : ℤ)
  [S.X₁.IsStrictlyGE n] [S.X₂.IsStrictlyGE n] [S.X₃.IsStrictlyGE n]

/-- The connecting morphism `X₃ ⟶ X₁⟦1⟧` in the bounded-below derived category of a short exact sequence of complexes. -/
def sesδ : DerivedCategory.Plus.Q.obj (toPlus S n).X₃ ⟶
    (DerivedCategory.Plus.Q.obj (toPlus S n).X₁)⟦(1 : ℤ)⟧ :=
  DerivedCategory.Plus.ι.preimage ((plusQIso (toPlus S n).X₃).hom ≫
    (DerivedCategory.triangleOfSES hS).mor₃ ≫ ((plusQIso (toPlus S n).X₁).inv)⟦(1 : ℤ)⟧' ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app _)

/-- The triangle in the bounded-below derived category attached to a short exact sequence of complexes. -/
def sesTriangle : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk (DerivedCategory.Plus.Q.map (toPlus S n).f)
    (DerivedCategory.Plus.Q.map (toPlus S n).g) (sesδ hS n)

set_option backward.isDefEq.respectTransparency false in

/-- `sesTriangle` agrees with Mathlib's triangle of a short exact sequence in the full derived category. -/
def sesTriangleIso :
    DerivedCategory.Plus.ι.mapTriangle.obj (sesTriangle hS n) ≅ DerivedCategory.triangleOfSES hS :=
  Triangle.isoMk _ _ (plusQIso (toPlus S n).X₁) (plusQIso (toPlus S n).X₂)
    (plusQIso (toPlus S n).X₃) (plusQIso_naturality (toPlus S n).f)
    (plusQIso_naturality (toPlus S n).g) (by
      change (DerivedCategory.Plus.ι.map (sesδ hS n) ≫
          (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app _) ≫
          ((plusQIso (toPlus S n).X₁).hom)⟦(1 : ℤ)⟧' =
        (plusQIso (toPlus S n).X₃).hom ≫ (DerivedCategory.triangleOfSES hS).mor₃
      rw [show DerivedCategory.Plus.ι.map (sesδ hS n) = _ from Functor.map_preimage _ _]
      simp)

end SES

section Map

variable {S S' : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (hS' : S'.ShortExact)
  (n n' : ℤ) [S.X₁.IsStrictlyGE n] [S.X₂.IsStrictlyGE n] [S.X₃.IsStrictlyGE n]
  [S'.X₁.IsStrictlyGE n'] [S'.X₂.IsStrictlyGE n'] [S'.X₃.IsStrictlyGE n'] (m : S ⟶ S')

end Map

section LES

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

variable {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (n : ℤ)
  [S.X₁.IsStrictlyGE n] [S.X₂.IsStrictlyGE n] [S.X₃.IsStrictlyGE n]

/-- The image of `sesTriangle` under the right derived functor of `F`. -/
abbrev rfSesTriangle : Triangle (DerivedCategory.Plus D) :=
  (rfMapTriangle F).obj (sesTriangle hS n)

variable {S' : ShortComplex (CochainComplex C ℤ)} (hS' : S'.ShortExact) (n' : ℤ)
  [S'.X₁.IsStrictlyGE n'] [S'.X₂.IsStrictlyGE n'] [S'.X₃.IsStrictlyGE n'] (m : S ⟶ S')

end LES

end General

end WeilConjectures.TraceFormula.Additivity


