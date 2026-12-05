-- Prove2me | Definitions.hex_bd.hex_21.Def_WeilConjectures_Etale_ShriekCompIsoAssocDefs
-- name    : WeilConjectures_Etale_ShriekCompIsoAssocDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:20.026886+00:00
-- url     : https://prove2.me/theorems/bd21243c-d62f-5b36-8f9c-33d840ed3982
-- title:
--   Transport of restriction and extension by zero along equal étale maps
-- statement:
--   If $h=h'$ are étale maps, then $h^*=h'^*$ and $h_!=h'_!$ as functors.
-- source:
--   Transport along an equality of maps; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c3.hex_23.Def_WeilConjectures_Etale_RestrCompIsoAssocDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of restriction and extension by zero along equal étale maps -/

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

universe u

/-- Equal étale maps give equal restriction functors. -/
theorem restr_congr_fun {U Z : Scheme.{u}} {h h' : U ⟶ Z} [Etale h] [Etale h'] (e : h = h') :
    restr h = restr h' := by
  subst e; rfl

/-- Equal étale maps give equal extension-by-zero functors. -/
theorem shriek_congr_fun {U Z : Scheme.{u}} {h h' : U ⟶ Z} [Etale h] [Etale h'] (e : h = h') :
    shriek h = shriek h' := by
  subst e; rfl

end WeilConjectures.Etale


