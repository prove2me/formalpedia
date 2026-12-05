-- Prove2me | Definitions.hex_19.hex_3c.Def_WeilConjectures_Etale_ProLimitSections
-- name    : WeilConjectures_Etale_ProLimitSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:20.546282+00:00
-- url     : https://prove2.me/theorems/193c1537-dba1-5072-bffc-fd4310169890
-- title:
--   Sheafification of the left Kan extension to a limit
-- statement:
--   In the limit setting, `toSh p F` is the sheafification map of the left Kan extension $p^{-1}_{\mathrm{pre}}F$ of an abelian sheaf $F$ on $Y_{ét}$ along base change to $X_\infty$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bd.hex_79.Def_WeilConjectures_Etale_ProLimitGlue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheafification of the left Kan extension to a limit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (F : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})

/-- The sheafification map of the left Kan extension to the limit. -/
abbrev toSh : lanP p F ⟶ sheafify (Scheme.smallEtaleTopology c.pt) (lanP p F) :=
  toSheafify (Scheme.smallEtaleTopology c.pt) (lanP p F)

end WeilConjectures.Etale.ProLim


