-- Prove2me | Definitions.hex_f2.hex_63.Def_Tile_Construction_Select_InteriorLift
-- name    : Tile_Construction_Select_InteriorLift
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:45:21.391129+00:00
-- url     : https://prove2.me/theorems/f26329bb-6a42-54a4-9e17-29c3ac48113c
-- title:
--   Tile.Construction.Select.InteriorLift
-- statement:
--   Interior source lifts of `SourceRegistration`: the birth contact and the receiver family.
--
--   Definition layer of module `Tile.Construction.Select.InteriorLift` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/InteriorLift.lean

import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_eb.hex_a1.Def_Tile_Construction_Tower_PositiveParent_grp

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

/-- **Receiver contact** at one source role: every positive U* contact of the role's tile is
at a blocked cell of the role, or is a receiver successor of the role at that neighbour with
that full tile.  This is the physical classification of the role's outgoing faces in its own
context (the source analysis §4 `ForwardFibreAt`, restricted to the receiver graph). -/
def ReceiverContact (context : ReceiverContext code) (before : ReceiverRole hcode hseed context) :
    Prop :=
  ∀ (e : Direction 3) (t : TileType 3 (GluePort String)),
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw before.move.2 t
        e →
    nbr before.move.1 e ∈ (AuthSource.receiver context before : AuthSource code hcode hseed).Blk ∨
      ∃ after : ReceiverRole hcode hseed context,
        ReceiverEdge before after ∧ after.move = (nbr before.move.1 e, t)

end Receiver

end

end Tile.Construction.Select.InteriorLift


