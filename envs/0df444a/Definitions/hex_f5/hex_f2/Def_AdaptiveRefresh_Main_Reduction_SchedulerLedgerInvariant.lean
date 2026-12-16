-- Prove2me | Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T07:49:03.44587+00:00
-- url     : https://prove2.me/theorems/f5f2a992-acdc-5036-956d-9d9ee8df1d53
-- title:
--   The invariant linking packed output rows to parked child pieces
-- statement:
--   Track the graph rows, reverse ownership pointers, and per-piece linked lists.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_08.hex_03.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput
import Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Definitions.hex_cc.hex_ea.Def_AdaptiveRefresh_Main_Reduction_SchedulerDirectory
import Definitions.hex_43.hex_6b.Def_AdaptiveRefresh_Main_Reduction_SchedulerReconciliationScan
import Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure SchedulerEraseRow (s : ArithmeticState) (position : ℕ) : Prop where
  indexed : s.nm (s.nr 44) = position+1
  inside : position < s.nm 0
  room : 3*s.nm 0 < s.nr 56
  stride : s.nr 41 = 8*2^s.nr 2
  node : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44)
  last : LedgerNode (s.nr 2) (s.nr 56) (s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0)))
  next : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 44+s.nr 41))
  prev : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 44+s.nr 41+s.nr 41))
  positions : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) s

/-- Effects of a packed ledger edit outside the visible output arena. -/
structure PackedLedgerFrame (s t : ArithmeticState) (height : ℕ) : Prop where
  arrays : ∀ a, 3*height < a → a < s.nr 56 → t.nm a = s.nm a ∧ t.rm a = s.rm a
  child : ∀ ctx < 2^s.nr 2, 0 < ctx → ∀ i,
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i
  log : ∀ i, t.nm (ledgerLogAddress (s.nr 2) (s.nr 56) i) = s.nm (ledgerLogAddress (s.nr 2) (s.nr 56) i)
  coordinator : ∀ i, (∀ k, i ≠ 8*k+1 ∧ i ≠ 8*k+3) →
    contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) 0 i = contextBankView s.rm (s.nr 56) (s.nr 2) 0 i

/-- Interpret each packed row as the contribution of one row in a child
checkpoint. Row addresses are stable when packed positions move. -/
structure SchedulerLedgerContents (s : ArithmeticState) (row : ℕ → ℕ → Option Edge)
    (nodes : ℕ → List ℕ) : Prop where
  positions : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) s
  rows : ∀ slot index, slot < 2^s.nr 2 →
    let addr := ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0
    match row slot index with
    | none => s.nm addr = 0
    | some edge => ∃ position, s.nm addr = position+1 ∧ (readOutput s)[position]? = some edge
  owners : ∀ position < s.nm 0, ∃ slot index, slot < 2^s.nr 2 ∧
    (row slot index).isSome = true ∧
    s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (position+1)) =
      ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0
  ring : ∀ slot, 2 ≤ slot → slot < s.nr 59 →
    let head := ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0
    (head::nodes slot).Nodup ∧ LedgerCycle s.nm (8*2^s.nr 2) head (nodes slot) ∧
    (∀ index, ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0 ∈ nodes slot ↔
      (row slot index).isSome = true) ∧
    (∀ addr ∈ nodes slot, ∃ index, addr = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)

private def contractedRow (piece : ExpanderPiece) (edge : Edge) : Option Edge :=
  projectLedgerEdge piece.parent edge

/-- At a dispatcher boundary, the parked children and their packed
contributions describe the same live pieces. -/
structure SchedulerLiveLedger (regs : List (Bool × ℕ)) (batches : List PieceBatch)
    (s : ArithmeticState) where
  slot : ℕ → ℕ
  paused : ℕ → InteractionState
  buffers : ℕ → ArithmeticState
  rows : ℕ → ℕ → Option Edge
  nodes : ℕ → List ℕ
  directory : ∀ key, s.nm (pieceContextAddress s key) = slot key
  keys : (batches.map fun b => b.start.key).Nodup
  slots : (batches.map fun b => slot b.start.key).Nodup
  absent : ∀ key, (∀ b ∈ batches, b.start.key ≠ key) → slot key = 0
  allocated : ∀ b ∈ batches, 2 ≤ slot b.start.key ∧ slot b.start.key < s.nr 59
  nextFits : s.nr 59 ≤ 2^s.nr 2
  children : ∀ b ∈ batches, StoredChild regs (atContext s (slot b.start.key)) (paused b.start.key).machine
  metadata : ∀ b ∈ batches, ∀ j : Fin 9,
    s.nm (metadataHead (atContext s (slot b.start.key))+j.val) =
      (buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)
  bufferBanks : ∀ b ∈ batches,
    (buffers b.start.key).nm = s.nm ∧ (buffers b.start.key).rm = s.rm ∧ (buffers b.start.key).nr 56 = s.nr 56
  graph : ∀ b ∈ batches, (paused b.start.key).G = b.checkpoint.live
  projected : ∀ b ∈ batches, ∀ index,
    rows (slot b.start.key) index = ((readOutput (paused b.start.key).machine)[index]?).bind (contractedRow b.checkpoint)
  inactive : ∀ ctx, (∀ b ∈ batches, slot b.start.key ≠ ctx) → ∀ index, rows ctx index = none
  ledger : SchedulerLedgerContents s rows nodes

end AdaptiveRefresh.Main.Reduction


