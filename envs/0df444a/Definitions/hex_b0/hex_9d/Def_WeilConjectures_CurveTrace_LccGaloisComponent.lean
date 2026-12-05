-- Prove2me | Definitions.hex_b0.hex_9d.Def_WeilConjectures_CurveTrace_LccGaloisComponent
-- name    : WeilConjectures_CurveTrace_LccGaloisComponent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:38.704285+00:00
-- url     : https://prove2.me/theorems/b09dff73-a1d7-5957-aeb8-9bd3a04114c0
-- title:
--   Deck transformations as automorphisms of schemes
-- statement:
--   `deckSchemeIso R e`: the deck transformation of $e$ as an automorphism of the underlying scheme of the frame cover.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6a.hex_8c.Def_WeilConjectures_CurveTrace_LccFrameDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Deck transformations as automorphisms of schemes -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale WeilConjectures.Etale.Torsor
open WeilConjectures.Etale.LocConstU

namespace WeilConjectures.CurveTrace.FrameCover

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}
  {M : Type u} [AddCommGroup M] {U : X.Etale} (R : RelRepr L M U)

/-- The deck transformation as an automorphism of the underlying scheme. -/
def deckSchemeIso (e : M ≃+ M) : R.P.left ≅ R.P.left :=
  (etaleToScheme X).mapIso (deckIso R e)

variable [Finite M]

end WeilConjectures.CurveTrace.FrameCover


