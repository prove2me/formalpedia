-- Prove2me | Definitions.hex_57.hex_ec.Def_Tile_Construction_Transport_SenderPrime
-- name    : Tile_Construction_Transport_SenderPrime
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:21:59.691091+00:00
-- url     : https://prove2.me/theorems/57ec10f0-c2ad-4248-a971-67e1c606daeb
-- title:
--   Tile.Construction.Transport.SenderPrime
-- statement:
--   The joint sender induction P⁺ (setting A) and its consumers.
--
--   Definition layer of module `Tile.Construction.Transport.SenderPrime` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/SenderPrime.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_bf.hex_b0.Def_Tile_Construction_Dispatch_Anchor
import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp
import Definitions.hex_dd.hex_5e.Def_Tile_Construction_Transport_WitnessTransport

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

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

/-- **The transport facts of the outgoing chain** (transport proof §2.3 `O[ρ, bay]`, §1.6):
the root-indexed static invariant `O`, created at an anchored canonical root's FAN gate,
preserved along outgoing source edges, and at the TDN.12 → Q6 handoff delivering the spent
`outMarks` word of the root's record `chosen + 1` on the root's side into a receiver whose block
is one `segDir` step from the sender block.  Instance:
`Tile.Construction.Passes.Out.OutgoingEnvelope` (an earlier draft TWD). -/
structure ChainFacts (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  O : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root → ℕ →
      Tile.Construction.Passes.Out.OutgoingSource.Occurrence → Prop
  entry : ∀ (φ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
      (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor φ x →
    Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed φ.source.root →
    Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode φ.source.root → ∃ bay,
        O φ.source.root bay x
  step : ∀ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
    (x y : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
    Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor x y → O ρ bay x → O ρ bay y
  owner : ∀ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
      (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
    O ρ bay x → x.owner = ρ.word.sender
  envelope : ∀ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
    (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence), O ρ bay x →
    Tile.Construction.Invariant.RootOwnership.EnvelopeAt code.tiles.length x.owner True x.position
  handoff : ∀ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
    (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) (r : ReceiverContext code),
    O ρ bay x →
    x.source.handoff x.frame = some (.q6 r.original true r.firstFrame) →
    ∃ (dig : Bool × Bool) (k : ℕ),
      r.original.bits = true :: bits (render (Tile.Construction.Chain.Word.spentContent k
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
              (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)))
        (outMarks ρ.side (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
              (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
          (ρ.chosen.val + 1))) ∧
      Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir
          (outSide ρ.side (digVal dig))).step
        r.receiver = ρ.word.sender

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **Backed below `o`**: every cell is a seed cell or is placed by a strict raw ancestor of `o`. -/
def BackedBelow (raw : RawSkeleton history) (o : history.NonseedOccurrence) {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed finish block target) : Prop :=
  ∀ cell ∈ w.cells,
    (simulator code hcode hseed).seed (cellPos block cell) ≠ none ∨
    ∃ a : history.NonseedOccurrence,
      (history.placement a).position = cellPos block cell ∧ Anc raw a o ∧
        history.rank a < history.rank o

/-- **(ii) `SrcEnc`**: the receiver's input encodes a row, Q6 restores the pristine counters,
and the source tile has an exact witness one `segDir` step away, backed by ancestors of `head`. -/
def SrcEnc (raw : RawSkeleton history) (head : history.NonseedOccurrence)
    (r : ReceiverContext code) : Prop :=
  ∃ (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length),
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 r.original.bits p s ∧
    r.selectWord.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
      p s ∧
    ∃ b : Position 2, b = Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir
        s).step r.receiver ∧
      ∃ w : ExactDecoderWitness code hcode hseed finish b
          (Tile.Construction.Select.CarriedWordSelection.recTile code p hp),
        BackedBelow raw head w

/-- **(i), (iii) at a dispatch root**: anchored, canonical, and the sender's Commit of the record
`chosen + 1` at the sender block, backed by ancestors of `o`. -/
def DispatchInv (raw : RawSkeleton history) (o : history.NonseedOccurrence)
    (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) : Prop :=
  Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ ∧
  Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ ∧
  ∃ (a : ℕ) (ha : 1 ≤ a ∧ a ≤ code.tiles.length), a = ρ.chosen.val + 1 ∧
    ∃ b : Position 2, b = ρ.word.sender ∧
      ∃ w : ExactDecoderWitness code hcode hseed finish b
          (Tile.Construction.Select.CarriedWordSelection.recTile code a ha),
        BackedBelow raw o w

/-- The invariant at a registered source. -/
def InvAt (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (o : history.NonseedOccurrence) : AuthSource code hcode hseed → Prop
  | .receiver r _ =>
      ∃ head : history.NonseedOccurrence, Anc raw head o ∧
        (∃ (col : Fin r.original.bits.length) (idx : Fin (r.q6Moves col).length),
          (ancestry.registration head).source = .receiver r (.q6 col idx) ∧
          col.val = 0 ∧ idx.val = 0) ∧
        SrcEnc raw head r
  | .selectStation _ _ => True
  | .selectReturn _ _ => True
  | .dispatch d => DispatchInv raw o d.source.root
  | .outgoing x =>
      ∃ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
          (φ : history.NonseedOccurrence)
        (φd : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
        (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ o ∧
        F.O ρ bay x

end

end Tile.Construction.Transport.SenderPrime


