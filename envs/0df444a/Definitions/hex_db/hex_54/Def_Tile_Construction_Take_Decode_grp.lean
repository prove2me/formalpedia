-- Prove2me | Definitions.hex_db.hex_54.Def_Tile_Construction_Take_Decode_grp
-- name    : Tile_Construction_Take_Decode_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:53:17.452028+00:00
-- url     : https://prove2.me/theorems/db54581b-70d8-5f50-ac5e-efbd11daa874
-- title:
--   Take.Decode and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Take.Auth`, `Tile.Construction.Take.Decode`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/Auth.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/Decode.lean

import Definitions.hex_bb.hex_85.Def_Tile_Construction_Select_Payload
import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0

-- source: Tile.Construction.Take.Auth
section

set_option autoImplicit false

namespace Tile.Construction.Take.Auth

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Native.CommitLegal

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The receiver's input encodes a SELECT row whose source tile is represented, in the
BEFORE state, one `segDir` step from the receiving block. -/
def SourceEncoded (before : (simulator code hcode hseed).State)
    (context : ReceiverContext code) : Prop :=
  ∃ (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s),
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1
      (Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir s).step
          context.receiver) =
        some (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)

end Tile.Construction.Take.Auth



end

-- source: Tile.Construction.Take.Decode
section

set_option autoImplicit false

namespace Tile.Construction.Take.Decode

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- OPEN, lane (A) (M4 §1 ActualHeadHasBinder; M1/M2 §2.4): the original input
of every actual CD context encodes a SELECT row at the native counter width.
Proved for seed receivers (`Tile.Construction.Take.Auth.seed_sourceEncoded`); for TRAVEL-fed
receivers it is the `hTravel` residual of `first_decode_legality`. -/
def CdInputEncoded (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (src : (SourceHistory.finite placements run).NonseedOccurrence)
        (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      ∃ (p : Nat) (s : Fin 4),
        Tile.Construction.Select.Payload.Encodes code hcode
            (Tile.Construction.Model.Scale.widths code.tiles.length).1
          context.original.bits p s

/-- OPEN, static (M4 §2.4 "the actual earlier advertised PASS stores"; M1/M2
§3.2): the option path of a semantic TAKE station on an encoded word wrote `0` at
every earlier site bit. (A semantic TAKE needs an untaken state, and a site flag
writes its T bit exactly at a semantic TAKE, `flag_step_written`.) -/
def TakeSitesPassed (code : CanonicalTargetCode 2) (hcode : code.Valid) : Prop :=
  ∀ (role : SelectStationRole), role.odd = false → role.IsTake →
    ∀ (p : Nat) (s : Fin 4),
      Tile.Construction.Select.Payload.Encodes code hcode
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 role.word.bits p s →
    ∀ j, Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 j <
        role.column.val →
      role.trace.writtenPrefix[Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 j]? = some false

end

end Tile.Construction.Take.Decode



end


