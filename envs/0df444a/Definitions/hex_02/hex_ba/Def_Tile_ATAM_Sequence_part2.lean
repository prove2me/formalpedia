-- Prove2me | Definitions.hex_02.hex_ba.Def_Tile_ATAM_Sequence_part2
-- name    : Tile_ATAM_Sequence_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:09:10.676002+00:00
-- url     : https://prove2.me/theorems/02ba0f4f-66f0-4598-b9c1-73b17077bdf0
-- title:
--   Tile.ATAM.Sequence (part 2)
-- statement:
--   Finite and omega aTAM assembly sequences.
--
--   Second part of the definition layer of module `Tile.ATAM.Sequence` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_ATAM_Sequence`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/Sequence.lean

import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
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
import Definitions.hex_4d.hex_de.Def_Tile_ATAM_Connectivity_part2
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_f6.hex_6f.Def_Tile_ATAM_System_part2
import Mathlib.Data.Finset.Basic

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace OmegaSequence

end OmegaSequence

/-- The paper-facing production relation: either a finite reflexive-transitive
history or the result of a `Nat`-indexed omega assembly sequence. -/
def Produces (S : System d Label) (before after : S.State) : Prop :=
  S.FiniteProduces before after ∨ S.OmegaProduces before after

end System

end ATAM

end Tile


