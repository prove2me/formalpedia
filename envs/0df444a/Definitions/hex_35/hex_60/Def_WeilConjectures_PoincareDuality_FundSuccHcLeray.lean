-- Prove2me | Definitions.hex_35.hex_60.Def_WeilConjectures_PoincareDuality_FundSuccHcLeray
-- name    : WeilConjectures_PoincareDuality_FundSuccHcLeray
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T18:13:07.399904+00:00
-- url     : https://prove2.me/theorems/3560f7d5-14d1-5f60-a071-c8e3cd81270b
-- title:
--   Constant integer sheaves and derived Hom
-- statement:
--   `zSh X` is the constant sheaf $\mathbb Z$; `hcLerayH X r` the functor $\operatorname{Hom}(\mathbb Z[-r],-)$ on the derived category.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant integer sheaves and derived Hom -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The constant sheaf `ℤ` on `X`. -/
abbrev zSh (X : Scheme.{0}) : SmallEtaleAbelianSheaf X :=
  (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).obj (AddCommGrpCat.of (ULift ℤ))

/-- The functor `Hom(ℤ[-r], -)` on the derived category. -/
abbrev hcLerayH (X : Scheme.{0}) (r : ℕ) :=
  preadditiveCoyoneda.obj (op ((shiftFunctor (DerivedCategory (SmallEtaleAbelianSheaf X))
    (-(r : ℤ))).obj ((DerivedCategory.singleFunctor _ 0).obj (zSh X))))

end WeilConjectures.PoincareDuality.FundSucc


