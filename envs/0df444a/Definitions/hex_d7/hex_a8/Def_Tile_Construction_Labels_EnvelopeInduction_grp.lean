-- Prove2me | Definitions.hex_d7.hex_a8.Def_Tile_Construction_Labels_EnvelopeInduction_grp
-- name    : Tile_Construction_Labels_EnvelopeInduction_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:30:54.67849+00:00
-- url     : https://prove2.me/theorems/d7a821ba-a502-5842-93d4-d2c8621b6d08
-- title:
--   Labels.EnvelopeInduction and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Labels.SenderOutputs`, `Tile.Construction.Labels.EnvelopeInduction`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/SenderOutputs.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/EnvelopeInduction.lean

import Definitions.hex_bb.hex_85.Def_Tile_Construction_Select_Payload
import Definitions.hex_10.hex_4d.Def_Tile_Construction_Invariant_RootOwnership

-- source: Tile.Construction.Labels.SenderOutputs
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SenderOutputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Prefix.DecoderWitness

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

/-- The pristine projection of a counter block. -/
def Pristine (cb : List (List (Bool × Bool))) : List (List Bool) :=
  cb.map fun field => field.map Prod.fst

/-- **The receiver's input encodes a SELECT row of a framed content with native-width counters whose
pristine projection is the seed's, and the seed probe.** -/
def ReceiverWordEncoded (r : ReceiverContext code) : Prop :=
  ∃ (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) (p : ℕ) (s : Fin 4)
    (_hp : 1 ≤ p ∧ p ≤ code.tiles.length),
    r.original.bits = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s ∧
    Tile.Construction.Select.Select.Framed
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe) ∧
    (∀ field ∈ cb, field.length = (Tile.Construction.Model.Scale.widths code.tiles.length).1) ∧
    Pristine cb = Pristine (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length) ∧
    probe = Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end

end Tile.Construction.Labels.SenderOutputs



end

-- source: Tile.Construction.Labels.EnvelopeInduction
section

set_option autoImplicit false

namespace Tile.Construction.Labels.EnvelopeInduction

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Invariant.RootOwnership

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

/-- A SELECT station role of an anchored receiver context: the receiver's
normalized word version, select side, even row parity and select frame
(exactly the data fixed by `AuthSourceEdge.receiverSelect`). -/
def SelectAnchored (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (role : SelectStationRole) : Prop :=
  ∃ context : ReceiverContext code, role.word = context.selectWord ∧
    role.side = context.selectSide ∧ role.odd = false ∧ role.frame = context.selectFrame hcode hseed

/-- The same anchoring for SELECT's extra and keyed return. -/
def SelectReturnAnchored (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (role : SelectReturnRole) : Prop :=
  ∃ context : ReceiverContext code, role.word = context.selectWord ∧
    role.side = context.selectSide ∧ role.odd = false ∧ role.frame = context.selectFrame hcode hseed

/-- OPEN, static: every receiver role of every context is in the receiver cube. -/
def ReceiverCube (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) role.move.1 =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver

/-- OPEN, static: every anchored SELECT station is in its receiver's cube. -/
def SelectCube (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ role : SelectStationRole, SelectAnchored code hcode hseed role →
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) role.position =
      Tile.Construction.Encoding.GridLayout.slice.embed role.word.sender

/-- OPEN, static: every anchored SELECT return is in its receiver's cube. -/
def SelectReturnCube (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ role : SelectReturnRole, SelectReturnAnchored code hcode hseed role →
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) role.position =
      Tile.Construction.Encoding.GridLayout.slice.embed role.word.sender

/-- OPEN: a dispatch/outgoing source invariant pair with its envelopes. -/
structure DispatchOutgoingEnvelope (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  D : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence → Prop
  O : Tile.Construction.Passes.Out.OutgoingSource.Occurrence → Prop
  /-- A history fact about registered dispatch occurrences, supplied separately
  (`registrationEnvelope_of`'s `canon`); for the R5 envelope it is the canonical
  root content (`Tile.Construction.Dispatch.Anchor.CanonicalRoot`). -/
  C : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence → Prop
  entry : ∀ (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (before : SelectReturnRole)
    (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
    AuthSourceEdge (code := code) (hcode := hcode) (hseed := hseed) ref
      (.selectReturn before choice) (.dispatch after) →
    SelectReturnAnchored code hcode hseed before → C after → D after
  dispatch_step : ∀ before after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor before after → D before →
        D after
  outgoing_entry : ∀ (before : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor before after → D before →
        O after
  outgoing_step : ∀ before after : Tile.Construction.Passes.Out.OutgoingSource.Occurrence,
    Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor before after → O before → O after
  dispatch_cube : ∀ role : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence, D role →
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) role.position =
      Tile.Construction.Encoding.GridLayout.slice.embed role.owner
  outgoing_envelope : ∀ role : Tile.Construction.Passes.Out.OutgoingSource.Occurrence, O role →
    EnvelopeAt code.tiles.length role.owner True role.position

/-- The source invariant carried along authenticated edges. -/
def AnchoredSource (D : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence → Prop)
    (O : Tile.Construction.Passes.Out.OutgoingSource.Occurrence → Prop) :
        AuthSource code hcode hseed → Prop
  | .receiver _ _ => True
  | .selectStation role _ => SelectAnchored code hcode hseed role
  | .selectReturn role _ => SelectReturnAnchored code hcode hseed role
  | .dispatch role => D role
  | .outgoing role => O role

/-- The registered-dispatch history fact `C`, read on any source. -/
def DispatchCanon (C : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence → Prop) :
    AuthSource code hcode hseed → Prop
  | .dispatch role => C role
  | _ => True

/-- `C` holds at every registered dispatch occurrence of every authenticated
ancestry (with materials), in the binders of `RegistrationEnvelope`. -/
def RegisteredCanon (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
        (C : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence → Prop) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source)
    (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ child : history.NonseedOccurrence,
      DispatchCanon (code := code) (hcode := hcode) (hseed := hseed) C
        (ancestry.registration child).source

end

end Tile.Construction.Labels.EnvelopeInduction



end


