-- Prove2me | Definitions.hex_6b.hex_69.Def_WeilConjectures_CurveTrace_PerfectPullbackSquareSupport
-- name    : WeilConjectures_CurveTrace_PerfectPullbackSquareSupport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:20:27.756809+00:00
-- url     : https://prove2.me/theorems/6b69da36-0ea3-5a0b-a4fb-564aba00ddf6
-- title:
--   Pullbacks along a commutative square
-- statement:
--   `supportPullbackSquareIso`: for $a\circ g=b\circ j$, $a^{*}g^{*}\cong b^{*}j^{*}$; in particular $a^{*}g^{*}F=0$ when $j^{*}F=0$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullbacks along a commutative square -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The isomorphism of pullback functors along a commutative square. -/
def supportPullbackSquareIso {U Y V X : Scheme.{0}}
    (a : U ⟶ Y) (g : Y ⟶ X) (b : U ⟶ V) (j : V ⟶ X) (h : a ≫ g = b ≫ j) :
    smallEtalePullback g ⋙ smallEtalePullback a ≅
      smallEtalePullback j ⋙ smallEtalePullback b :=
  (smallEtalePullbackComp a g).symm ≪≫
    eqToIso (congrArg smallEtalePullback h) ≪≫ smallEtalePullbackComp b j

theorem supportPullbackSquare_isZero {U Y V X : Scheme.{0}}
    (a : U ⟶ Y) (g : Y ⟶ X) (b : U ⟶ V) (j : V ⟶ X) (h : a ≫ g = b ≫ j)
    (F : SmallEtaleAbelianSheaf X) (hF : IsZero ((smallEtalePullback j).obj F)) :
    IsZero ((smallEtalePullback a).obj ((smallEtalePullback g).obj F)) :=
  ((smallEtalePullback b).map_isZero hF).of_iso ((supportPullbackSquareIso a g b j h).app F)

variable {Z X Y : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (g : Y ⟶ X)

end WeilConjectures.CurveTrace


