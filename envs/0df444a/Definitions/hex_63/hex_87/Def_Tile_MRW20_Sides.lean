-- Prove2me | Definitions.hex_63.hex_87.Def_Tile_MRW20_Sides
-- name    : Tile_MRW20_Sides
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:46:34.943216+00:00
-- url     : https://prove2.me/theorems/638770bb-64d4-4327-8924-be8e9fe3f3cb
-- title:
--   Tile.MRW20.Sides
-- statement:
--   MRW20 Section 4 common layer: the conclusion, the Shield-lemma interface, the unique easternmost last tile.
--
--   Definition layer of module `Tile.MRW20.Sides` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Sides.lean

import Definitions.hex_2c.hex_74.Def_Tile_MRW20_Spans
import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- The conclusion of MRW20 §4: `P` is pumpable or fragile (Def. 4, Def. 6; B4, B10). -/
def PumpableOrFragile (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw) : Prop :=
  Pumpable S P ∨ FragilePath S P

/-- **Row 16 interface — Lemma 3.1, first sentence** (mrw. 712–714, repaired Definition 7 =
`IsShield`; Definition 6, mrw. 488–497).  For every temperature-one system over `Label`, a
producible path with a shield `(i, j, k)` is pumpable with pumping vector `P_i P_j` or is
fragile.  "Pumpable with pumping vector `v`" (Def. 6) is: some pair `p < q` pumps and
`P_p P_q = v`; the pair need not be `(i, j)` (the induction of Lemma 3.1 produces some pair
with that displacement).  The vector is written with `pathPos`; it equals
`TypedPath.pumpVector P p q` (B10).  Not proved here: §4 takes it as one explicit hypothesis,
and its consumers use only the disjunction `Pumpable ∨ FragilePath`. -/
def ShieldLemmaStatement (Label : Type*) [DecidableEq Label] : Prop :=
  ∀ (S : System 2 Label), S.TemperatureOne → ∀ (P : TypedPath 2 S.glue.interactionLaw),
    ProduciblePath S P → ∀ i j k, IsShield S P i j k →
      (∃ p q, ∃ (hpq : p < q) (hq : q < P.nodes.length), PumpsAt S P p q hpq hq ∧
          pathPos P q - pathPos P p = pathPos P j - pathPos P i) ∨
        FragilePath S P

section Geometry

variable {law : Model.InteractionLaw (GluePort Label)}

end Geometry

section LastEast

variable (S : System 2 Label)

/-- **Rows 38, 39, 42, 44 hypothesis** (mrw. 2462–2464): the last tile of `P` is the unique
easternmost tile of `σ ∪ asm(P)`: every seed tile and every other tile of `P` is strictly
west of it. -/
def LastUniqueEast (P : TypedPath 2 S.glue.interactionLaw) : Prop :=
  (∀ q ∈ S.seed.support, q 0 < P.last.1 0) ∧
    ∀ a, a + 1 < P.nodes.length → pathPos P a 0 < P.last.1 0

variable {S} {P : TypedPath 2 S.glue.interactionLaw}

end LastEast

end MRW20

end Tile


