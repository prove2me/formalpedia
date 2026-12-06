-- Prove2me | Definitions.hex_bf.hex_b0.Def_Tile_Construction_Dispatch_Anchor
-- name    : Tile_Construction_Dispatch_Anchor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:51:10.531937+00:00
-- url     : https://prove2.me/theorems/bfb096de-e427-5b5b-af0b-4242a26d839c
-- title:
--   Tile.Construction.Dispatch.Anchor
-- statement:
--   The dispatch half of `DispatchOutgoingEnvelope`: root anchoring.
--
--   Definition layer of module `Tile.Construction.Dispatch.Anchor` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/Anchor.lean

import Definitions.hex_42.hex_9d.Def_Tile_Construction_Transport_RenderFields
import Definitions.hex_d7.hex_a8.Def_Tile_Construction_Labels_EnvelopeInduction_grp

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Anchor

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece PieceJoin)

/-- A dispatch root continuing an anchored SELECT return: exactly the data
fixed by `AuthSourceEdge.selectDispatch`. -/
def AnchoredRoot (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (root : Root) : Prop :=
  ∃ (context : ReceiverContext code) (before : SelectReturnRole),
    before.word = context.selectWord ∧ before.side = context.selectSide ∧
    before.odd = false ∧ before.frame = context.selectFrame hcode hseed ∧
    root.word.bits = before.exit.output ∧ root.word.sender = before.word.sender ∧
    root.side = before.side ∧ root.parity = before.odd ∧ root.frame = before.frame

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The SELECT→dispatch edge creates an anchored root. -/
theorem anchoredRoot_entry {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {before : SelectReturnRole}
    {choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (hedge : AuthSourceEdge (code := code) (hcode := hcode) (hseed := hseed) ref
      (.selectReturn before choice) (.dispatch after))
    (hb : Tile.Construction.Labels.EnvelopeInduction.SelectReturnAnchored code hcode hseed before) :
    AnchoredRoot code hcode hseed after.source.root := by
  cases hedge with
  | selectDispatch _ _ _ root phase column trace piece body last word sender job version anchor
      side parity frame phaseZero columnZero first pending =>
    obtain ⟨context,hw,hsd,ho,hf⟩ := hb
    rw [piece]
    exact ⟨context,_,hw,hsd,ho,hf,word,sender,side,parity,frame⟩

/-- Every piece join stays inside one root. -/
theorem join_root {a b : SourcePiece} (h : PieceJoin a b) : a.root = b.root := by
  cases h <;> rfl

theorem pending_root
    {parent child : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement parent child) :
    parent.source.root = child.source.root := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement at h
  split at h
  next root phase c before root' phase' c' after hp hc =>
    rw [hp, hc]
    exact h.1
  next => exact h.elim

theorem branch_root {parent child : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch parent child) :
    parent.source.root = child.source.root := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch at h
  split at h
  next root live root' live' bay hp hc =>
    rw [hp, hc]
    exact h.1
  next => exact h.elim

/-- Every dispatch source edge keeps the root. -/
theorem root_of_successor
    {before after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor before after) :
    before.source.root = after.source.root := by
  obtain g := h.graph
  cases g with
  | serial source _ _ => rw [source]
  | pending _ refine _ => exact pending_root refine
  | join join _ _ _ => exact join_root join
  | fanBranch branch => exact branch_root branch

/-- OPEN, static: every piece of an anchored dispatch root is in the owner's cube. -/
def DispatchCube (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ role : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
      AnchoredRoot code hcode hseed role.source.root →
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) role.position =
      Tile.Construction.Encoding.GridLayout.slice.embed role.owner

/-- **Canonical root content**: the root content renders as `codeContent` with the seed's
counters and probe (`Tile.Construction.Seed.MacroSeedWord.seedCB`, `seedProbe`); the digits are free
(FAN writes them). Rendered equality (`Tile.Construction.Transport.RenderFields.RenderedEq`), not
literal equality: `render` never reads `tab` outside the records `1..n`. -/
def CanonicalRoot (code : CanonicalTargetCode 2) (hcode : code.Valid) (root : Root) : Prop :=
  ∃ dig : Bool × Bool, Tile.Construction.Transport.RenderFields.RenderedEq root.content
    (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))

/-- OPEN (history; owner: the sender induction, `docs/r5-sender-fibre-proof.md`
SenderWord with `cb := seedCB n`, `probe := seedProbe n`): every registered
dispatch occurrence has a canonical root. -/
def RootsCanonical (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  Tile.Construction.Labels.EnvelopeInduction.RegisteredCanon code hcode hseed
    (fun r => CanonicalRoot code hcode r.source.root)

/-- OPEN: the outgoing half, entered only at a gate of an anchored canonical dispatch root. -/
structure OutgoingFromDispatch (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  O : Tile.Construction.Passes.Out.OutgoingSource.Occurrence → Prop
  outgoing_entry : ∀ (before : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor before after →
    AnchoredRoot code hcode hseed before.source.root →
    CanonicalRoot code hcode before.source.root → O after
  outgoing_step : ∀ before after : Tile.Construction.Passes.Out.OutgoingSource.Occurrence,
    Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor before after → O before → O after
  outgoing_envelope : ∀ role : Tile.Construction.Passes.Out.OutgoingSource.Occurrence, O role →
    Tile.Construction.Invariant.RootOwnership.EnvelopeAt code.tiles.length role.owner True
        role.position

/-- **`DispatchOutgoingEnvelope` from the dispatch cube and the outgoing half.** -/
def dispatchOutgoingEnvelope_of (cube : DispatchCube code hcode hseed)
    (out : OutgoingFromDispatch code hcode hseed) :
    Tile.Construction.Labels.EnvelopeInduction.DispatchOutgoingEnvelope code hcode hseed where
  D := fun r => AnchoredRoot code hcode hseed r.source.root ∧ CanonicalRoot code hcode r.source.root
  O := out.O
  C := fun r => CanonicalRoot code hcode r.source.root
  entry := fun _ _ _ _ hedge hb hc => ⟨anchoredRoot_entry hedge hb, hc⟩
  dispatch_step := fun _ _ h hb => (root_of_successor h) ▸ hb
  outgoing_entry := fun before after edge hb => out.outgoing_entry before after edge hb.1 hb.2
  outgoing_step := out.outgoing_step
  dispatch_cube := fun role hb => cube role hb.1
  outgoing_envelope := out.outgoing_envelope

end Tile.Construction.Dispatch.Anchor



end


