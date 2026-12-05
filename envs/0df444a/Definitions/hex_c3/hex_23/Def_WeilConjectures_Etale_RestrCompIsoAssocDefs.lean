-- Prove2me | Definitions.hex_c3.hex_23.Def_WeilConjectures_Etale_RestrCompIsoAssocDefs
-- name    : WeilConjectures_Etale_RestrCompIsoAssocDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:39.230299+00:00
-- url     : https://prove2.me/theorems/c323e745-f0d2-5e69-ab5a-f76cf22ab4f0
-- title:
--   Transport of the restriction of a sheaf along an equality of étale maps
-- statement:
--   If $h=h'$ are étale maps and $F$ is a sheaf, then $h^*F=h'^*F$.
-- source:
--   Transport along an equality of maps; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of the restriction of a sheaf along an equality of étale maps -/

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

universe u

/-- Equal étale maps give equal restrictions of a sheaf. -/
theorem restr_obj_congr {U Z : Scheme.{u}} {h h' : U ⟶ Z} [Etale h] [Etale h'] (e : h = h')
    (F : SmallEtaleAbelianSheaf Z) : (restr h).obj F = (restr h').obj F := by
  subst e; rfl

end WeilConjectures.Etale


