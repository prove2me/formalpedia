-- Prove2me | Definitions.hex_46.hex_2f.Def_WeilConjectures_Etale_PullbackH0
-- name    : WeilConjectures_Etale_PullbackH0
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:33:21.97219+00:00
-- url     : https://prove2.me/theorems/462fdcdf-53c0-51d7-b217-9fa88188e735
-- title:
--   Constant sections of constant sheaves
-- statement:
--   For an abelian group $A$ and an étale object $T$ of $X$ (universe $0$), `cst A T a` is the section of the constant sheaf $\underline A$ over $T$ given by $a$; it is compatible with restriction.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_67.hex_19.Def_WeilConjectures_Etale_CurveSystems
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant sections of constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (A : Ab.{1})

/-- The constant section of a constant sheaf given by an element of the group. -/
abbrev cst {X : Scheme.{0}} (T : SmallEtaleSite X) (a : A) : ToType ((const X A).obj.obj (op T)) :=
  (toSheafify (smallEtaleSiteTopology X) ((Functor.const _).obj A)).app (op T) a

lemma cst_map {X : Scheme.{0}} {T T' : SmallEtaleSite X} (w : T' ⟶ T) (a : A) :
    (const X A).obj.map w.op (cst A T a) = cst A T' a := by
  have h := (toSheafify (smallEtaleSiteTopology X) ((Functor.const _).obj A)).naturality w.op
  simp only [Functor.const_obj_map] at h
  exact (ConcreteCategory.congr_hom h a).symm

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

end WeilConjectures.Etale


