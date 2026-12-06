-- Prove2me | Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
-- name    : Tile_Construction_Intake_ProspectiveReceiver_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:06:44.675054+00:00
-- url     : https://prove2.me/theorems/95d522a0-bd93-5aba-b14c-cf9605f52c18
-- title:
--   Intake.ProspectiveReceiver and 2 more modules
-- statement:
--   Definition layer of 3 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Intake.DeliveryMoves`, `Tile.Construction.Intake.DeliveredContext`, `Tile.Construction.Intake.ProspectiveReceiver`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Intake_DeliveredContext_deliveredInput_shape`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryMoves.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveredContext.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/ProspectiveReceiver.lean

import Definitions.hex_90.hex_7e.Def_Tile_Construction_Transport_TrunkTraces_part2
import Theorems.hex_1d.hex_53.Thm_Tile_Construction_Intake_DeliveredContext_deliveredInput_shape
import Definitions.hex_08.hex_0f.Def_Tile_Construction_Transport_BayWord
import Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp

-- source: Tile.Construction.Intake.DeliveryMoves
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryMoves

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Intake.DeliveryLinks (Move)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece CbpExit)

noncomputable section

/-- Source moves placed by a native frame. -/
def placed (f : NativeFrame) (ms : List StringMove) : List Move :=
  ms.map fun m => (f.place m.1, m.2)

/-- The placed moves of a dispatch piece. -/
def pieceMoves (P : SourcePiece) : List Move := placed P.frame P.moves

/-- The raw station of row `r` at column `c` of a word of length `L` (the shape of
`SourcePiece.moves (.cbpStation …)` and `SelectStationRole.sourcePrefix`). -/
def stationRaw (side : Fin 4) (odd : Bool) (L c : Nat) (r : Tile.Construction.Select.Select.Row) :
    List StringMove :=
  ((cbpData side odd).slots r.b r.bp).map fun slot =>
    (Position.translate (cbpStationOrigin side odd L c) slot.1,
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          ((cbpData side odd).tile slot.2.1 r)))

section Select

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

/-- The rest of the TAKE station after the TAKE slot. -/
def takeRest (sel : SourceSelection cert x u) : List Move :=
  placed sel.role.frame
    ((stationRaw sel.role.side sel.role.odd sel.role.word.bits.length sel.role.column.val
      sel.role.trace.row).drop (sel.role.slot.val + 1))

/-- The stations of the columns after the TAKE column. -/
def laterStations (sel : SourceSelection cert x u) : List Move :=
  ((List.finRange sel.role.word.bits.length).filter fun c => sel.role.column.val < c.val).flatMap
    fun c => placed sel.role.frame
      (stationRaw sel.role.side sel.role.odd sel.role.word.bits.length c.val
        (Tile.Construction.Select.Tail.colTrace sel.exit c.val c.isLt).row)

/-- **The SELECT continuation** (transport proof §2.4 item 1). -/
def selectContinuation (sel : SourceSelection cert x u) : List Move :=
  takeRest sel ++ laterStations sel ++ placed sel.role.frame sel.exit.extraMoves ++
    placed sel.role.frame sel.exit.returnMoves

end Select

section Trunk

variable (root : Root)

/-- Phase `phase`: its stations, extra and keyed return. -/
def phaseMoves (phase : Fin (root.content.n + 1)) : List Move :=
  ((List.finRange (root.phaseWord phase.val).bits.length).flatMap fun c =>
      pieceMoves (.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          phase c))) ++
    pieceMoves (.cbpExtra root phase (Tile.Construction.Transport.TrunkTraces.phaseExit root phase)
        rfl) ++
    pieceMoves (.cbpReturn root phase (Tile.Construction.Transport.TrunkTraces.phaseExit root phase)
        rfl)

/-- FUP pass `pass`: stations, prefix, segments in source order, head. -/
def fupMoves (pass : Fin 9) : List Move :=
  ((List.finRange (root.fupWord pass).bits.length).flatMap fun c =>
      pieceMoves (.fupStation root pass c)) ++
    pieceMoves (.fupPrefix root pass) ++
    ((List.finRange (root.fupWord pass).bits.length).flatMap fun s =>
      pieceMoves (.fupSegment root pass s)) ++
    pieceMoves (.fupHead root pass)

/-- FAN toward `bay`: stations, reset, the head up to the bay fork, the bay gate. -/
def fanMoves (bay : Fin 3) : List Move :=
  ((List.finRange root.fanWord.bits.length).flatMap fun c =>
      pieceMoves (.fanStation root c)) ++
    pieceMoves (.fanReset root (Tile.Construction.Transport.BayWord.fanFinalState_done root)) ++
    (pieceMoves (.fanHead root (Tile.Construction.Transport.BayWord.fanFinalState_done root))).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1) ++
    pieceMoves (.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done root) bay)

/-- **The dispatch trunk** of `root` toward `bay` (transport proof §2.4 item 2). -/
def trunkMoves (bay : Fin 3) : List Move :=
  (List.finRange (root.content.n + 1)).flatMap (phaseMoves root) ++
    (List.finRange 9).flatMap (fupMoves root) ++ fanMoves root bay

end Trunk

/-- **The SELECT continuation and the dispatch trunk** of a source selection toward `bay`. -/
def delivery {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
        (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) : List Move :=
  selectContinuation sel ++ trunkMoves sel.root bay

end

end Tile.Construction.Intake.DeliveryMoves



end

-- source: Tile.Construction.Intake.DeliveredContext
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveredContext

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Out.CarriedWord (render digVal outMarks outSide)

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.PayloadScale (r5C r5M R5Shape)

open Tile.Construction.Prefix.Source (ReceiverContext receiverC receiverM receiverProbe)

noncomputable section

section CastFields

variable {C M C' M' : ℕ} (hC : C = C') (hM : M = M') (I : DeliveredInput C M)

end CastFields

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

/-- **`deliveredContext`** (transport proof §2.4): the receiver context rooted at a fresh HEAD of
`y` on side `side`, whose original word is the completed artifact `completedWord n w dig u` sent
by the incoming neighbour `(incoming y side).1`, retained with anchor `gate`, job `job` and
version `version`; `head` is the HEAD's reference. -/
def deliveredContext (y : Position 2) (side : Fin 4)
    (gate head : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (job version : ℕ) (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label)) :
    ReceiverContext code where
  receiver := y
  side := side
  original := ⟨(Tile.Construction.Model.ServiceInstallLayout.incoming y side).1, gate, job, version,
    Tile.Construction.Intake.DeliverySource.completedWord code hcode code.tiles.length w dig u⟩
  gate := gate
  head := head
  fields := deliveredInput hcode w dig u
  word_eq := (deliveredInput_word hcode w dig u).symm
  sender_eq := rfl
  shape := deliveredInput_shape hcode w dig u
  probe_eq := deliveredInput_ds hcode w dig u

variable (y : Position 2) (side : Fin 4) (gate head :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
  (job version : ℕ) (w : Side) (dig : Bool × Bool) (u : TileType 2 (GluePort code.Label))

end

end Tile.Construction.Intake.DeliveredContext



end

-- source: Tile.Construction.Intake.ProspectiveReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveReceiver

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Edge)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.SourceSelection

open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide exitSide)

open Tile.Construction.Passes.Out.CarriedWord (outMarks)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId digVal_chainDigits)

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

variable {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}

variable {x : Position 2} {u : TileType 2 (GluePort code.Label)}

/-- The bay's actual installed exit edge, from the selected root's owner. -/
def edge (sel : SourceSelection cert x u) (bay : Fin 3) : Edge :=
  (sel.root.word.sender, exitSide (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex sel.root.side)
      bay)

/-- Future metadata constructs a context; it does not assert an actual receiver occurrence. -/
def context (sel : SourceSelection cert x u) (bay : Fin 3)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat) : ReceiverContext code :=
  Tile.Construction.Intake.DeliveredContext.deliveredContext hcode
    (destination (edge sel bay)) (receivingSide (edge sel bay))
    futureGate futureHead sel.root.word.job futureVersion
    (-sel.root.side) (chainDigits bay) u

end

end Tile.Construction.Intake.ProspectiveReceiver



end


