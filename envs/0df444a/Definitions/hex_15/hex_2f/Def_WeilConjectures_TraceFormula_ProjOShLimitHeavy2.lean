-- Prove2me | Definitions.hex_15.hex_2f.Def_WeilConjectures_TraceFormula_ProjOShLimitHeavy2
-- name    : WeilConjectures_TraceFormula_ProjOShLimitHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:53:17.928023+00:00
-- url     : https://prove2.me/theorems/152fee0c-c534-56d7-8027-4bcfcf422e5a
-- title:
--   The map of strict henselizations is an isomorphism
-- statement:
--   In the limit situation, `rho p s'` is an isomorphism (`isIso_rho_of_isLimit`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_59.hex_60.Thm_WeilConjectures_TraceFormula_Proj_rho_injective
import Definitions.hex_7f.hex_f0.Def_WeilConjectures_TraceFormula_ProjOShLimitHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map of strict henselizations is an isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section BcN

variable {X X' : Scheme.{u}} (g : X' ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

end BcN

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I] {E : I ⥤ Y.Etale}
  [∀ i, IsAffine (E.obj i).left] {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ c.pt)

variable (l : I) (W : (E.obj l).left.Etale) [IsAffine W.left]
  (lz : Spec (.of Ω) ⟶ (limObj (c := c) l W).left) (hlz : lz ≫ (limObj (c := c) l W).hom = s')

include hc hp in

theorem isIso_rho_of_isLimit : IsIso (rho p s') :=
  (ConcreteCategory.isIso_iff_bijective _).2 ⟨rho_injective hc p hp s', rho_surjective hc p hp s'⟩

end WeilConjectures.TraceFormula.Proj


