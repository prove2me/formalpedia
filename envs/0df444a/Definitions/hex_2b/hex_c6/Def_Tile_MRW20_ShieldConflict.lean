-- Prove2me | Definitions.hex_2b.hex_c6.Def_Tile_MRW20_ShieldConflict
-- name    : Tile_MRW20_ShieldConflict
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:11:35.723194+00:00
-- url     : https://prove2.me/theorems/2bc63dab-2216-4054-a694-dc87a345369b
-- title:
--   Tile.MRW20.ShieldConflict
-- statement:
--   MRW20 Lemma 3.1, the repaired conflict arm.
--
--   Definition layer of module `Tile.MRW20.ShieldConflict` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/ShieldConflict.lean

import Definitions.hex_78.hex_d1.Def_Tile_MRW20_ShieldLemmaProof
import Definitions.hex_b5.hex_fc.Def_Tile_MRW20_Init
import Definitions.hex_60.hex_fb.Def_Tile_MRW20_CaseBReset
import Definitions.hex_3c.hex_6e.Def_Tile_MRW20_SideRegion

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

open Route TwoWay

variable {Label : Type*} [DecidableEq Label]

/-- A typed continuation after `P_{0..i}` whose complete micro-embedding is in the shield
workspace and which contains a tile-type conflict with `P_{i+1..k}`. -/
def ShieldConflictWitness
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) : Prop :=
  ∃ Q : TypedWord 2 (GluePort Label),
    (∀ x, Route.EmbPt (TypedWord.positions Q) x → h.cut.ClosedRight x) ∧
    ∃ parent : Node 2 (GluePort Label),
      ∃ W : TypedPath 2 S.glue.interactionLaw,
        SeedAnchored S parent W ∧
        W.nodes = P.nodes.take (i + 1) ++ Q ∧
        ∃ z ∈ Q, ∃ r,
          i + 1 ≤ r ∧ r ≤ k ∧
          z.1 = pathPos P r ∧ z.2 ≠ (pathNode P r).2

namespace Route

end Route

@[simp] theorem typedWord_positions_singleton
    {d : ℕ} {PortState : Type*} (z : Node d PortState) :
    TypedWord.positions [z] = [z.1] := rfl

/-- The typed word `P_{i+1}, …, P_j`. -/
def shieldMiddle
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) (i j : ℕ) : TypedWord 2 (GluePort Label) :=
  (P.nodes.drop (i + 1)).take (j - i)

end MRW20

end Tile


