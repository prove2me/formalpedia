-- Prove2me | Definitions.hex_b2.hex_16.Def_Tile_Construction_Native_ProgramSerialization
-- name    : Tile_Construction_Native_ProgramSerialization
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:51:46.371825+00:00
-- url     : https://prove2.me/theorems/b216eac8-e811-45c0-835d-3346c9e58b0e
-- title:
--   Tile.Construction.Native.ProgramSerialization
-- statement:
--   The R5Star decoder table and program adequacy.
--
--   Definition layer of module `Tile.Construction.Native.ProgramSerialization` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/ProgramSerialization.lean

import Definitions.hex_b0.hex_d2.Def_Tile_Construction_Native_ExecutableDecoder
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic

set_option autoImplicit false

namespace Tile.Construction.Native.ProgramSerialization

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.ExecutableDecoder (row decodeRank commitB centreAt sideAt centreIdx seedId index)

open Tile.Simulation.BoundedLengthSearch (firstBelow)

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The complete decoder table of a target code at its native scale. -/
def decoderRows (code : CanonicalTargetCode 2) : List (Option ℕ) :=
  ProgramData.rowsOf Tile.Construction.Platform.Platform.tileIndex
      (Tile.Construction.Model.Repr.blockScale code.tiles.length)
    (row code)

end

end Tile.Construction.Native.ProgramSerialization


