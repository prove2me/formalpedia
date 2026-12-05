-- Prove2me | Definitions.hex_33.hex_a1.Def_WeilConjectures_P1Proper_N18FiniteHeavy
-- name    : WeilConjectures_P1Proper_N18FiniteHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:53.854912+00:00
-- url     : https://prove2.me/theorems/33a18acb-e28b-5f29-a8b0-26d32cbd7f2e
-- title:
--   Higher direct images vanish on finite pushforwards
-- statement:
--   For $i$ and $f\circ i$ finite, $R^{n+1}f_*(i_*G)=0$ for every sheaf $G$ and every $n$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 54.2 (tag 03QC), Leray spectral sequence, p. 82. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
import Definitions.hex_c7.hex_c8.Def_WeilConjectures_P1Proper_N18Finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images vanish on finite pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.N18

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Push

variable {D Y : Scheme.{u}} (i : D ⟶ Y)

variable [(smallEtalePushforward i).PreservesHomology]

variable {X : Scheme.{u}} (f : Y ⟶ X)

theorem isZero_higherDirectImage_pushforward_finite [IsFinite i] [IsFinite (i ≫ f)]
    (G : SmallEtaleAbelianSheaf D) (n : ℕ) :
    IsZero ((higherDirectImage f (n + 1)).obj ((smallEtalePushforward i).obj G)) := by
  have : (smallEtalePushforward (i ≫ f)).Additive := inferInstance
  have : (smallEtalePushforward i ⋙ smallEtalePushforward f).PreservesHomology :=
    preservesHomology_of_iso (smallEtalePushforwardComp i f).symm
  exact isZero_higherDirectImage_pushforward i f G n

end Push

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [IsFinite f]

end BaseChange

end WeilConjectures.P1Proper.N18


