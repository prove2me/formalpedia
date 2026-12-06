-- Prove2me | Definitions.hex_12.hex_81.Def_Tile_ATAM_Paths_Compatible
-- name    : Tile_ATAM_Paths_Compatible
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:33:08.230452+00:00
-- url     : https://prove2.me/theorems/1281d111-f612-41f1-9c1d-738f09b635a0
-- title:
--   Tile.ATAM.Paths.Compatible
-- statement:
--   Compatible-prefix replay and persistent conflicts.
--
--   Definition layer of module `Tile.ATAM.Paths.Compatible` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Paths/Compatible.lean

import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
import Definitions.hex_19.hex_b8.Def_Tile_ATAM_Replay
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedWord

/-- The partial assembly of a word: the first node at a position wins.  On a
position-simple word every node is read back exactly (`asm_of_mem`). -/
def asm (w : TypedWord d PortState) : Configuration (Position d) (TileType d PortState) :=
  w.foldr (fun n c => Configuration.place c n.1 n.2) Configuration.empty

@[simp] theorem asm_nil : asm ([] : TypedWord d PortState) = Configuration.empty := rfl

theorem asm_cons (n : Node d PortState) (w : TypedWord d PortState) :
    asm (n :: w) = Configuration.place (asm w) n.1 n.2 := rfl

/-- A conflict: some node of the word sits at a position occupied in `α` by a different
tile type.  This is typed disagreement, not geometric intersection. -/
def Conflict (α : Configuration (Position d) (TileType d PortState))
    (w : TypedWord d PortState) : Prop :=
  ∃ n ∈ w, ∃ t, α n.1 = some t ∧ t ≠ n.2

end TypedWord

open TypedWord

variable {Label : Type*} [DecidableEq Label]

namespace Example

end Example

end Paths

end ATAM

end Tile


