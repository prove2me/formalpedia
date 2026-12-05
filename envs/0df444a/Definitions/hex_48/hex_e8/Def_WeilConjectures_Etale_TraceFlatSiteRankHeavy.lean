-- Prove2me | Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
-- name    : WeilConjectures_Etale_TraceFlatSiteRankHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:26.452722+00:00
-- url     : https://prove2.me/theorems/48e850d1-ff09-5033-b4c5-972868032613
-- title:
--   Weights of a clopen piece of a base-changed flat finite map sum to its rank
-- statement:
--   For a cartesian square $X'=X\times_YY'$ with $f$ finite, $p:X'\to Y'$ finite flat, and an open and closed $i:P\to X'$, the weights of the fibre points of $f$ corresponding to the fibre points of $p\circ i$ over $q$ sum to the rank of $p\circ i$ at $q$ (`finsum_pieceWeight_baseChange`).
--
--   This is a heavy companion: it holds this statement, which the module's light part leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Weights of a clopen piece of a base-changed flat finite map sum to its rank -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

theorem finsum_pieceWeight_baseChange {P X Y X' Y' : Scheme.{0}}
    (f : X ⟶ Y) [IsFinite f] (p : X' ⟶ Y') [pFin : IsFinite p]
    (i : P ⟶ X') [iOpen : IsOpenImmersion i] [iClosed : IsClosedImmersion i] [pFlat : Flat p]
    {r : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback r p f v)
    {K : Type} [Field K] [IsAlgClosed K] (q : Spec (.of K) ⟶ Y') :
    (∑ᶠ t : FibPt (i ≫ p) q,
      fibreWeight f (q ≫ v) (fibPtEquiv h q (piecePoint p q i t))) =
        (i ≫ p).finrank (q default) := by
  letI : IsFinite (i ≫ p) := MorphismProperty.comp_mem @IsFinite i p
    ((IsClosedImmersion.iff_isFinite_and_mono i).mp iClosed).1 pFin
  letI : Flat (i ≫ p) := MorphismProperty.comp_mem @Flat i p inferInstance pFlat
  exact (finsum_congr fun t ↦ (fibreWeight_baseChange f p q h (piecePoint p q i t)).symm).trans
    (finsum_pieceWeight p q i)

end WeilConjectures.Etale.TraceFlat


