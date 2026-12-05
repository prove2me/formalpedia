-- Prove2me | Definitions.hex_63.hex_5d.Def_WeilConjectures_TraceFormula_GlueCtfLineFibre
-- name    : WeilConjectures_TraceFormula_GlueCtfLineFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:44:53.81216+00:00
-- url     : https://prove2.me/theorems/635d09ea-3ec7-5ca7-af94-520c4e82a83e
-- title:
--   Residue field of a strict henselization
-- statement:
--   `strictResidueMap s`: the map from the residue field of $\mathcal O^{sh}_s$ to $\Omega$ for a separably closed geometric point $s$ of $\operatorname{Spec}A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Residue field of a strict henselization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Additivity

namespace WeilConjectures.TraceFormula.Glue

/-- The map from the residue field of the strict henselization at `s` to `Ω`. -/
def strictResidueMap {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    (OSh s ⧸ IsLocalRing.maximalIdeal (OSh s)) →+* Ω :=
  Ideal.Quotient.lift _ (shToΩ s).hom (fun x hx ↦ (mem_maximalIdeal_iff s x).1 hx)

end WeilConjectures.TraceFormula.Glue


