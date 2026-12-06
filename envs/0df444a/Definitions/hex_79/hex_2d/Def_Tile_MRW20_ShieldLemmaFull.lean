-- Prove2me | Definitions.hex_79.hex_2d.Def_Tile_MRW20_ShieldLemmaFull
-- name    : Tile_MRW20_ShieldLemmaFull
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:14:03.78766+00:00
-- url     : https://prove2.me/theorems/792dd2bd-f4c8-44d3-9043-c4abbe024ff5
-- title:
--   Tile.MRW20.ShieldLemmaFull
-- statement:
--   MRW20 Lemma 3.1, the full repaired statement.
--
--   Definition layer of module `Tile.MRW20.ShieldLemmaFull` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/ShieldLemmaFull.lean

import Definitions.hex_2b.hex_c6.Def_Tile_MRW20_ShieldConflict
import Definitions.hex_7b.hex_2a.Def_Tile_MRW20_ResetClaimR

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

variable (Label) in
/-- **Lemma 3.1, repaired** (S43; mrw. 712–717): pump with the shield vector, or a workspace
conflict witness. -/
def ShieldLemmaFullStatement : Prop :=
  ∀ (S : System 2 Label), S.TemperatureOne →
    ∀ (P : TypedPath 2 S.glue.interactionLaw), ProduciblePath S P →
      ∀ i j k (h : IsShield S P i j k), PumpsWithVector S P i j ∨ ShieldConflictWitness h

section Adapters

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Adapters

end MRW20

end Tile


