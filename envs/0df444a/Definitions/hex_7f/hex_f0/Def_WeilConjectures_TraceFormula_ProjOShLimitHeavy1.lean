-- Prove2me | Definitions.hex_7f.hex_f0.Def_WeilConjectures_TraceFormula_ProjOShLimitHeavy1
-- name    : WeilConjectures_TraceFormula_ProjOShLimitHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:58.628308+00:00
-- url     : https://prove2.me/theorems/7ff0880b-6bc9-55ae-aaa6-b51391b1ad94
-- title:
--   The map of strict henselizations is surjective
-- statement:
--   In the limit situation, `rho p s'` is surjective (`rho_surjective`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_41.hex_3e.Thm_WeilConjectures_TraceFormula_Proj_exists_limNbhd

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map of strict henselizations is surjective -/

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
theorem rho_surjective : Function.Surjective (rho p s') := by
  intro x
  obtain ⟨N, r, rfl⟩ := Concrete.colimit_exists_rep (shDiagram s') x
  obtain ⟨l, W, hW, lz, hlz, ⟨b⟩⟩ := exists_limNbhd hc s' N.unop
  have := isAffine_stage l W
  obtain ⟨j, t, ht⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit (stageD l W)
    (stageCone (c := c) l W) (isLimitStage hc l W) (b.1.left.appTop r)
  refine ⟨colimit.ι (shDiagram (s' ≫ p)) (op (stageN p hp s' l W lz hlz j)) t, ?_⟩
  rw [rho_stageN]
  erw [ht]
  exact germ_eq b r

end WeilConjectures.TraceFormula.Proj


