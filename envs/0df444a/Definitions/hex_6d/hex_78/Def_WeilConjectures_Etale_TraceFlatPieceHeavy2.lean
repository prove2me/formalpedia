-- Prove2me | Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
-- name    : WeilConjectures_Etale_TraceFlatPieceHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:56.90627+00:00
-- url     : https://prove2.me/theorems/6d784264-5bfc-5acb-b005-861f295f40e0
-- title:
--   The weights of a flat piece sum to its rank
-- statement:
--   For an open immersion $i:P\to X$ with $f\circ i$ finite flat, the weights of the corresponding fibre points of $f$ sum to the rank of $f\circ i$ at $s$ (`finsum_pieceWeight`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_da.hex_53.Def_WeilConjectures_Etale_TraceFlatNormalizationHeavy1
import Definitions.hex_ee.hex_33.Def_WeilConjectures_Etale_TraceFlatPieceHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The weights of a flat piece sum to its rank -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {P X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y) (i : P ⟶ X)

variable [IsFinite f] [IsFinite (i ≫ f)] [IsAlgClosed K] [IsOpenImmersion i]

theorem finsum_pieceWeight [Flat (i ≫ f)] :
    (∑ᶠ t : FibPt (i ≫ f) s, fibreWeight f s (piecePoint f s i t)) =
      (i ≫ f).finrank (s default) := by
  exact (finsum_congr fun t ↦ (fibreWeight_piece f s i t).symm).trans
    (finsum_fibreWeight (i ≫ f) s)

end WeilConjectures.Etale.TraceFlat


