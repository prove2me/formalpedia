-- Prove2me | Definitions.hex_3b.hex_c3.Def_Tile_Construction_Orientation_SelectHeader
-- name    : Tile_Construction_Orientation_SelectHeader
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:39:51.052032+00:00
-- url     : https://prove2.me/theorems/3bc3174f-6807-575a-8a4e-c32c7019698d
-- title:
--   Tile.Construction.Orientation.SelectHeader
-- statement:
--   The installed even SELECT LU header's all-stock outgoing contact.
--
--   Definition layer of module `Tile.Construction.Orientation.SelectHeader` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Orientation_GateContacts_header_member_U5`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectHeader.lean

import Theorems.hex_ab.hex_fe.Thm_Tile_Construction_Orientation_GateContacts_header_member_U5

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeader

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

/-- The second symbolic slot in every installed even SELECT source recipe. -/
def lnKind : Kind :=
  ⟨some (4, [.s]), some (6, [.s]), none, none, none, none⟩

def sourceHeader (k : Fin 4) : PTile :=
  (tab k).base.data.luTile (tab k).selS

/-- An actual source row, obtained from WF rather than enumerated rows. -/
def sourceNext (k : Fin 4) : PTile :=
  (tab k).base.data.tile lnKind
    ((tab k).base.data.rowOf (tab k).selS false false)

def renderHeader (k : Fin 4) : PhysicalTile 3 String :=
  renderSelect k false (sourceHeader k)

def nextTile (k : Fin 4) : PhysicalTile 3 String :=
  renderSelect k false (sourceNext k)

def output (k : Fin 4) : Direction 3 := σk k xp

def nextPred (k : Fin 4) : Direction 3 := (output k).opposite

def edgeLabel (k : Fin 4) : String :=
  Tile.Construction.Select.Fibres.rlab k (4, [(tab k).selS.val])

/-- A fixed two-entry source prefix, not a computation over a stock. -/
theorem slots_prefix (k : Fin 4) (bp : Bool) :
    ∃ rest : List Slot, (tab k).base.data.slots false bp =
      (pos (-1) 1 1, (tab k).base.data.luKind, Tile.Construction.Select.Select.Mode.plain) ::
      (pos 0 1 1, lnKind, Tile.Construction.Select.Select.Mode.plain) :: rest := by
  refine ⟨((tab k).base.data.slots false bp).drop 2, ?_⟩
  fin_cases k <;> cases bp <;> rfl

/-- The stock is exactly U5; this seed is irrelevant to incomingTiles. -/
def reference : System 3 String :=
  Tile.Construction.Travel.TdnJ.oneTileSystem Tile.Construction.Platform.TileNumbering.glue
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock
    (Tile.Construction.Orientation.GateContacts.header 0)
        (Tile.Construction.Orientation.GateContacts.header_member_U5 0)

end Tile.Construction.Orientation.SelectHeader


