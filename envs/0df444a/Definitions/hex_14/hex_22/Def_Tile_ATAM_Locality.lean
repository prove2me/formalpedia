-- Prove2me | Definitions.hex_14.hex_22.Def_Tile_ATAM_Locality
-- name    : Tile_ATAM_Locality
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:11:10.800887+00:00
-- url     : https://prove2.me/theorems/14224e21-30eb-424a-ac02-1591afc28a84
-- title:
--   Tile.ATAM.Locality
-- statement:
--   Finite locality of attachment.
--
--   Definition layer of module `Tile.ATAM.Locality` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/Locality.lean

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

/-- Target cell together with every face neighbor relevant to one attachment
test. -/
def attachmentRegion {d : ℕ} (p : Geometry.Position d) :
    Finset (Geometry.Position d) :=
  insert p (Finset.univ.image fun direction : Geometry.Direction d =>
    Geometry.Position.translate direction.step p)

/-- Two raw assemblies expose the same complete finite view for an attachment
at `p`. -/
def SameAttachmentView {d : ℕ} {PortState : Type*}
    (small large : RawAssembly d PortState) (p : Geometry.Position d) : Prop :=
  ∀ q ∈ attachmentRegion p, small q = large q

namespace System.OmegaSequence

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end System.OmegaSequence

end ATAM

end Tile


