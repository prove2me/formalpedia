-- Prove2me | Definitions.hex_eb.hex_44.Def_WeilConjectures_CurveTrace_ConstantBaseChange
-- name    : WeilConjectures_CurveTrace_ConstantBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:18:33.380139+00:00
-- url     : https://prove2.me/theorems/eb44730f-b219-5b3d-ab23-31183ad9bda6
-- title:
--   The canonical map from a constant sheaf to its pushforward
-- statement:
--   For $f:Y\to X$ (universe $0$) and an abelian group $A$, `can f A`: $\underline A_X\to f_*\underline A_Y$ is the unit followed by $f^{*}\underline A\cong\underline A$. For $a$ étale, `restrConstIso`: $\underline A_Y\cong a^{*}_{\mathrm{res}}\underline A_C$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_90.hex_ff.Def_WeilConjectures_CurveTrace_ShriekCartesianPaste
import Definitions.hex_da.hex_05.Def_WeilConjectures_CurveTrace_TraceCurveNestedBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The canonical map from a constant sheaf to its pushforward -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ConstantBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => smallEtalePullbackPushforwardAdjunction

/-- The canonical map from a constant sheaf to the pushforward of the constant sheaf. -/
def can {X Y : Scheme.{0}} (f : Y ⟶ X) (A : Ab.{1}) : const X A ⟶ (smallEtalePushforward f).obj (const Y A) :=
  (adj f).unit.app (const X A) ≫ (smallEtalePushforward f).map (constIso f A).hom

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

section Mate
variable {C Y : Scheme.{0}} {a : Y ⟶ C} [Etale a] {β : C ⟶ C} {β' : Y ⟶ Y} (H : IsPullback β' a a β)

/-- The constant sheaf identified with the restriction of the constant sheaf along an étale map. -/
abbrev restrConstIso (A : Ab.{1}) : const Y A ≅ (restr a).obj (const C A) :=
  ((restrIsoPullback a).app (const C A) ≪≫ constIso a A).symm

end Mate

end WeilConjectures.CurveTrace.ConstantBaseChange


