-- Prove2me | Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal
-- name    : Tile_ATAM_Terminal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:11:50.768341+00:00
-- url     : https://prove2.me/theorems/247bc356-c1c5-404d-9351-3ea5ce998661
-- title:
--   Tile.ATAM.Terminal
-- statement:
--   Producibility, frontier, and terminality.
--
--   Definition layer of module `Tile.ATAM.Terminal` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/Terminal.lean

import Definitions.hex_02.hex_ba.Def_Tile_ATAM_Sequence_part2
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A legal state reached from the fixed anchored seed by finite or omega
growth. -/
def Producible (S : System d Label) (assembly : S.State) : Prop :=
  S.Produces S.seedState assembly

/-- A legal state with no outgoing one-tile production. -/
def Terminal (S : System d Label) (assembly : S.State) : Prop :=
  S.dynamics.Terminal assembly

end System

end ATAM

end Tile


