-- Prove2me | Definitions.hex_76.hex_bd.Def_Tile_Construction_Model_ServiceInstallLayout
-- name    : Tile_Construction_Model_ServiceInstallLayout
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:16:37.143873+00:00
-- url     : https://prove2.me/theorems/76bdb668-d148-42d7-9079-c84adc510660
-- title:
--   Tile.Construction.Model.ServiceInstallLayout
-- statement:
--   R5 service model, file 1: installation layout for the chain-0 gate (BOARD I2).
--
--   Definition layer of module `Tile.Construction.Model.ServiceInstallLayout` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Model/ServiceInstallLayout.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_5f.hex_c0.Def_Tile_ATAM_PassService
import Definitions.hex_40.hex_cb.Def_Tile_Construction_Encoding_GridLayout
import Definitions.hex_f5.hex_dd.Def_Tile_Construction_Prefix_StockProbeLabels_grp
import Definitions.hex_a1.hex_a6.Def_Tile_Construction_Chain_RetentionCommit

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

/-- The slice embedding the R5 witness uses (`Tile.Construction.Encoding.GridLayout.slice`, the
`z = 0` plane). -/
abbrev slice : SliceEmbedding 2 3 := Tile.Construction.Encoding.GridLayout.slice

/-- The planar step of side `s`: the `xy` part of `Tile.Construction.Chain.RetentionCommit.dirOf
s`. -/
def sideStep (s : Side) : Macro := ![(dirOf s).1, (dirOf s).2.1]

/-- The opposite side. -/
def opp (s : Side) : Side := s + 2

theorem opp_opp (s : Side) : opp (opp s) = s := by
  fin_cases s <;> rfl

theorem sideStep_opp (s : Side) : sideStep (opp s) = -sideStep s := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

theorem sideStep_ne_zero (s : Side) : sideStep s ≠ 0 := by
  fin_cases s <;> intro h <;>
    [have := congrFun h 1; have := congrFun h 0; have := congrFun h 1; have := congrFun h 0] <;>
    exact absurd this (by decide)

/-- The destination block of an edge. -/
def destination (e : Edge) : Macro := Position.translate (sideStep e.2) e.1

/-- The receiving side of an edge. -/
def receivingSide (e : Edge) : Side := opp e.2

/-- The unique edge entering side `s` of block `b`. -/
def incoming (b : Macro) (s : Side) : Edge := (Position.translate (sideStep s) b, opp s)

theorem incoming_destination (e : Edge) :
    incoming (destination e) (receivingSide e) = e := by
  obtain ⟨b, s⟩ := e
  simp only [incoming, destination, receivingSide, Position.translate, opp_opp, sideStep_opp]
  ext1
  · change -sideStep s + (sideStep s + b) = b
    abel
  · rfl

/-- The physical chain of each `Slot.outgoing` index: `0 ↦ 0`, `1 ↦ 1`,
`2 ↦ 3` (there is no physical chain 2). -/
def slotSite : Fin 3 → Site
  | 0 => .c0tdn
  | 1 => .c1tdn
  | 2 => .c3tdn

/-- The exit side of outgoing chain `j` of a sender that won on `winner`. -/
def exitSide (winner : Side) (j : Fin 3) : Side := face winner (slotSite j)

/-- Explicit quarter turns. -/
def rotSide : Side → Pt → Pt
  | 0, p => p
  | 1, p => (p.2.1, -p.1, p.2.2)
  | 2, p => (-p.1, -p.2.1, p.2.2)
  | 3, p => (-p.2.1, p.1, p.2.2)

/-- The gate's `x` offset in the receiver's centred frame. -/
def gX (n : ℕ) : ℤ := -32 * Lz n - 18

/-- The gate's `y` offset in the receiver's centred frame (depth `115`). -/
def gY (n : ℕ) : ℤ := -17 * hz n - 55

/-- **The chain-0 final TDN gate** of sender `b` running on side `s`. -/
def gateCell (n : ℕ) (b : Macro) (s : Side) : Cell :=
  place n (slice.embed b) s.val ((leg n .c0tdn).landing 12)

/-- **The receiver's first Q6SER reader cell**: directly above the gate. -/
def readerCell (n : ℕ) (b : Macro) (s : Side) : Cell :=
  place n (slice.embed b) s.val (Tile.Construction.Model.Scale.lift ((leg n .c0tdn).landing 12))

/-- An interface cell of the chain-0 seam: the gate or the first reader of an
edge. -/
inductive Port
  | gate (e : Edge)
  | reader (e : Edge)

/-- The cell of a port. -/
def Port.cell (n : ℕ) : Port → Cell
  | .gate e => gateCell n e.1 e.2
  | .reader e => readerCell n e.1 e.2

/-- **Logical writer of a port**: the gate belongs to the sender (the last TDN
placement is the sender's), the reader to the receiver (the Q6SER first `LU` is
exposed by the gate and placed by the receiver's intake, the seam rule of
`DeclaredPass`). -/
def Port.writer : Port → Macro
  | .gate e => e.1
  | .reader e => destination e

/-- The interface cells writer `b` owns. -/
def portOwn (n : ℕ) (b : Macro) : Set Cell := {p | ∃ r : Port, r.writer = b ∧ r.cell n = p}

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

/-- The delivered words of a code with `C + 1` Q6SER columns and probe length
`M + 2`: the actual keyed Q6SER input words. -/
def PayloadWords (C M : ℕ) : Set (List Bool) := {v | ∃ I : DeliveredInput C M, I.word = v}

/-- **The payload type**: delivered words, as a subtype. -/
abbrev Payload (C M : ℕ) := {v : List Bool // v ∈ PayloadWords C M}

/-- The payload of a delivered input. -/
def Payload.ofInput {C M : ℕ} (I : DeliveredInput C M) : Payload C M := ⟨I.word, I, rfl⟩

end Tile.Construction.Model.ServiceInstallLayout


