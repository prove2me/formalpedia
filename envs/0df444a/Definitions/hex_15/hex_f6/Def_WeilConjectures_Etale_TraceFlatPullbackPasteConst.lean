-- Prove2me | Definitions.hex_15.hex_f6.Def_WeilConjectures_Etale_TraceFlatPullbackPasteConst
-- name    : WeilConjectures_Etale_TraceFlatPullbackPasteConst
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:33:56.263758+00:00
-- url     : https://prove2.me/theorems/15f66412-cda8-5e64-975d-541ff0feedc9
-- title:
--   A normalizing isomorphism for iterated pullbacks of constant sheaves
-- statement:
--   For $j':U'\to P'$, $p':P'\to Y'$, $v:Y'\to Y$ and an abelian group $A$, `squareNormalizer` is the composite of the canonical isomorphisms identifying iterated pullbacks of $\underline A$ with $\underline A$ (private).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A normalizing isomorphism for iterated pullbacks of constant sheaves -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback

/-- The canonical isomorphism normalizing iterated pullbacks of a constant sheaf. -/
private abbrev squareNormalizer {U' P' Y' Y : Scheme.{0}} (j' : U' ⟶ P') (p' : P' ⟶ Y')
    (v : Y' ⟶ Y) (A : Ab.{1}) :=
  (PB j').map ((PB p').map (constIso v A).hom ≫ (constIso p' A).hom) ≫ (constIso j' A).hom

end WeilConjectures.Etale.TraceFlat


