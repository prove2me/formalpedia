-- Prove2me | Definitions.hex_45.hex_7c.Def_Tile_Construction_Return_Side
-- name    : Tile_Construction_Return_Side
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:32:35.042376+00:00
-- url     : https://prove2.me/theorems/457c611a-6585-4d01-8f39-a201e0ddf051
-- title:
--   Tile.Construction.Return.Side
-- statement:
--   Source RET side images. Every side is produced directly from the repaired.
--
--   Definition layer of module `Tile.Construction.Return.Side` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/Side.lean

import Definitions.hex_1c.hex_aa.Def_Tile_Construction_Return_SourceDecomposition
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Return.Side

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def sideLabel (s : Fin 4) (g : String) : String :=
  g.replace "#side0" ("#side" ++ toString s.val)

def sideTile (s : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  fun d => (t ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow s.val)).symm d)).map (sideLabel s)

def sideBase (s : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Return.SourceDecomposition.repair194.map (sideTile s)

def retFamily (j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j Tile.Construction.Return.SourceDecomposition.base

def sideFamily (s j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j (sideBase s)

def sideOfId (s : Fin 3) : Fin 4 := ⟨s.val + 1, by omega⟩

/-- The three image identities needed to transport the native RET and side
stocks. The public certificate has a small headline while its fields retain
the exact family equalities. -/
structure FrameStockCert : Prop where
  sideBase : ∀ s : Fin 4,
    (sideBase s).stock = Tile.Construction.Return.SourceDecomposition.repair194.stock.image
        (sideTile s)
  ret : ∀ j : Fin 4,
    (retFamily j).stock = Tile.Construction.Return.SourceDecomposition.base.stock.image
        (Tile.Construction.Frames.Frozen.tile j)
  side : ∀ s j : Fin 4,
    (sideFamily s j).stock =
      (Tile.Construction.Return.SourceDecomposition.repair194.stock.image (sideTile s)).image
          (Tile.Construction.Frames.Frozen.tile j)

end Tile.Construction.Return.Side


