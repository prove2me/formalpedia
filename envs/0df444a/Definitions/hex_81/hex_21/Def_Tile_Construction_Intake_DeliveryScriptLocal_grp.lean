-- Prove2me | Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
-- name    : Tile_Construction_Intake_DeliveryScriptLocal_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:06:06.658415+00:00
-- url     : https://prove2.me/theorems/81217e77-2df5-5ff1-a2cb-8b32aecc266d
-- title:
--   Intake.DeliveryScriptLocal and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Intake.DesiredTakeContinuation`, `Tile.Construction.Intake.DeliveryPrefixParents`, `Tile.Construction.Intake.DeliveryPrefixStock`, `Tile.Construction.Intake.DeliveryScriptLocal`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DesiredTakeContinuation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryPrefixParents.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryPrefixStock.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryScriptLocal.lean

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp

-- source: Tile.Construction.Intake.DesiredTakeContinuation
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DesiredTakeContinuation

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.Chain Tile.Construction.Progress.ColoredOneStep

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

abbrev Move := PhysicalMove 3 String

def desiredList (c : ReceiverContext code) (take : SelectStationRole) : List Move :=
  intakeScript hcode hseed c ++
    (c.retMoves hcode hseed ++ c.cdMoves hcode hseed ++
      entryScript (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take))

open Tile.Construction.Progress.CaseClaimNoEntry

def receiverRoles (c : ReceiverContext code) : List (ReceiverRole hcode hseed c) :=
  intakeRoles hcode hseed c ++
    (List.finRange (c.retMoves hcode hseed).length).map ReceiverRole.ret ++
    (List.finRange (c.cdMoves hcode hseed).length).map ReceiverRole.cd

end

end Tile.Construction.Intake.DesiredTakeContinuation



end

-- source: Tile.Construction.Intake.DeliveryPrefixParents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixParents

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit SourcePiece)

open Tile.Construction.Intake.DeliveryLinks (Move Serial SLink Linked)

open Tile.Construction.Passes.Fup.Links (Seam)

open Tile.Construction.Passes.Cbp.StationLinks (stationMoves)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

/-- The exact TAKE suffix at its own column, and the prescribed completed
station at every other column. Only the suffix starting at TAKE is emitted. -/
def selectChunk (sel : SourceSelection cert x u) (d : Fin sel.role.word.bits.length) : List Move :=
  if d.val=sel.role.column.val then
    (stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length
      sel.role.column.val sel.role.trace.row).drop sel.role.slot.val
  else stationMoves sel.role.side sel.role.odd sel.role.frame sel.role.word.bits.length d.val
    (Tile.Construction.Select.Tail.colTrace sel.exit d.val d.isLt).row

end Selection

end

end Tile.Construction.Intake.DeliveryPrefixParents



end

-- source: Tile.Construction.Intake.DeliveryPrefixStock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixStock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId)

open Tile.Construction.Intake.DeliveryLinks (Move)

open Tile.Construction.Intake.DeliveryMoves

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- `fork` names the prospective FAN fork; no future registration is assumed. -/
def pre (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
    (fork : EntryRef) : List Move :=
  delivery sel bay ++ Tile.Construction.Arm.Passes.armMoves sel.root bay fork

def routeTile (side : Fin 4) (odd : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (r : Tile.Construction.Family.SelectKeyedRoute.Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd key)
      (Tile.Construction.Family.SelectKeyedRoute.sourceFaces r))

open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf)

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin)

def NoExc (T : PhysicalTile 3 Label) : Prop :=
  ∀ e (ν : Mode) (q : Parity) ph bit first final n,
    T e ≠ some (.route ν q (.deposit ph bit first final) (.excursionEdge n))

def SafeLabel (g : Label) : Prop :=
  ∀ (ν : Mode) (q : Parity) ph bit first final n,
    g ≠ .route ν q (.deposit ph bit first final) (.excursionEdge n)

end

end Tile.Construction.Intake.DeliveryPrefixStock



end

-- source: Tile.Construction.Intake.DeliveryScriptLocal
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryScriptLocal

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
    Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Ambient compatibility of the exact prefix on the original positive-bond bay. -/
def PreCompatible (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
    alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3), destination (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y →
    ∀ (t : TileType 2 (GluePort code.Label)), t ∈ (code.system hcode).tileSet →
    0 < bondStrength (code.system hcode).glue.interactionLaw t u e →
    ∀ fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef,
      Tile.Construction.Progress.FirstMissing.Compatible G.1
          (Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)

end Tile.Construction.Intake.DeliveryScriptLocal



end


