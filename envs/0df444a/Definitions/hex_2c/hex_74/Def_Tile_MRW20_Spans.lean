-- Prove2me | Definitions.hex_2c.hex_74.Def_Tile_MRW20_Spans
-- name    : Tile_MRW20_Spans
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:42:17.026221+00:00
-- url     : https://prove2.me/theorems/2c74a6cf-3e2f-4af3-a0af-da07de68a646
-- title:
--   Tile.MRW20.Spans
-- statement:
--   MRW20 spans.
--
--   Definition layer of module `Tile.MRW20.Spans` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Spans.lean

import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_14.hex_9f.Def_Tile_ATAM_Transport2D

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*}

section Glue

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The direction of the bond `P_a → P_{a+1}` (meaningful for `a + 1 < |P|`, where the two
positions are adjacent). -/
def bondDir (P : TypedPath 2 law) (a : ℕ) : Direction 2 :=
  if pathPos P (a + 1) 0 = pathPos P a 0 + 1 then east
  else if pathPos P (a + 1) 0 = pathPos P a 0 - 1 then west
  else if pathPos P (a + 1) 1 = pathPos P a 1 + 1 then north
  else south

/-- **Row 41 (type of a glue, mrw. 2544–2546).**  The glue type of `glue(P_a P_{a+1})`: the
glue that `P_a` shows towards `P_{a+1}`. -/
def glueType (P : TypedPath 2 law) (a : ℕ) : GluePort Label :=
  (pathNode P a).2 (bondDir P a)

/-- The integer `x` of the glue column `x + 0.5` of a horizontal glue. -/
def glueColumn (P : TypedPath 2 law) (a : ℕ) : ℤ := min (pathPos P a 0) (pathPos P (a + 1) 0)

end Glue

section Spans

variable [DecidableEq Label] (S : System 2 Label)

/-- **Row 40 — Definition 10** (mrw. 2516–2525, repaired visibility).  `(s, n)` is a span of
`P`: `glue(P_s P_{s+1})` is visible from the south, `glue(P_n P_{n+1})` is visible from the
north, and both glues lie on one glue column. -/
def IsSpan (P : TypedPath 2 S.glue.interactionLaw) (s n : ℕ) : Prop :=
  GlueVisible S P s south ∧ GlueVisible S P n north ∧ (glueMid P s).1 = (glueMid P n).1

/-- **Row 40** ("the span of `P` on glue column `x`", mrw. 2524–2527). -/
def SpanOnColumn (P : TypedPath 2 S.glue.interactionLaw) (s n : ℕ) (x : ℤ) : Prop :=
  IsSpan S P s n ∧ glueColumn P s = x

end Spans

section Properties

variable {law : Model.InteractionLaw (GluePort Label)}

/-- **Row 41 — orientation** (mrw. 2529–2531, fn. 19).  `true`: up (resp. right), `s ≤ n`
(including `s = n`); `false`: down (resp. left). -/
def spanUp (s n : ℕ) : Bool := decide (s ≤ n)

/-- **Row 41 — pointing east** (mrw. 2533–2535): both glues point east. -/
def SpanPointsEast (P : TypedPath 2 law) (s n : ℕ) : Prop :=
  GluePoints P s east ∧ GluePoints P n east

/-- **Row 41 — type** (mrw. 2543–2546): the type of the first glue in growth order,
`glue(P_s P_{s+1})` if `s ≤ n`, else `glue(P_n P_{n+1})`. -/
def spanType (P : TypedPath 2 law) (s n : ℕ) : GluePort Label := glueType P (min s n)

/-- **Rows 41/45b — class**: orientation and type. -/
def spanClass (P : TypedPath 2 law) (s n : ℕ) : Bool × GluePort Label :=
  (spanUp s n, spanType P s n)

/-- **Row 41 — height** (mrw. 2547): `y_{P_n} − y_{P_s}`, by coordinates. -/
def spanHeight (P : TypedPath 2 law) (s n : ℕ) : ℤ := pathPos P n 1 - pathPos P s 1

end Properties

section Facts

variable [DecidableEq Label] {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

end Facts

namespace SpanExample

end SpanExample

end MRW20

end Tile


