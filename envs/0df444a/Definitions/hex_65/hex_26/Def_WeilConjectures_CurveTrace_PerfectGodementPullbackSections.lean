-- Prove2me | Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
-- name    : WeilConjectures_CurveTrace_PerfectGodementPullbackSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:39:06.844521+00:00
-- url     : https://prove2.me/theorems/6526cc31-4d32-5ce2-9226-b235f63efa6b
-- title:
--   Pullback of global sections
-- statement:
--   `sectionsPullback f`: the natural map $\Gamma(Y,-)\to\Gamma(X,f^{*}-)$ for $f:X\to Y$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_69.hex_99.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of global sections -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- The natural map from global sections to global sections of the pullback. -/
def sectionsPullback : CompactSupportModel.sectionsFunctor (X := Y) ⟶
    smallEtalePullback f ⋙ CompactSupportModel.sectionsFunctor (X := X) where
  app F := AddCommGrpCat.ofHom
    { toFun a := (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫ (smallEtalePullback f).map a
      map_zero' := by simp only [Functor.map_zero, comp_zero]
      map_add' a b := by
        exact (congrArg ((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫ ·)
          ((smallEtalePullback f).map_add (f := a) (g := b))).trans
            (Preadditive.comp_add _ _ _ _ _ _) }
  naturality F H a := by
    ext b
    change (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫
      (smallEtalePullback f).map (b ≫ a) =
        ((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫
          (smallEtalePullback f).map b) ≫ (smallEtalePullback f).map a
    rw [Functor.map_comp, Category.assoc]

end WeilConjectures.CurveTrace.Godement


