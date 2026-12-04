-- Prove2me | Definitions.hex_aa.hex_48.Def_DynStrings_Supplement_FusionHeapInsertExisting
-- name    : DynStrings_Supplement_FusionHeapInsertExisting
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T04:20:24.806705+00:00
-- url     : https://prove2.me/theorems/aa4878c9-9049-54f4-921b-3a8df013f3aa
-- title:
--   Heap insertion at an existing column and writeback
-- statement:
--   The node keeps the free-slot mask and the packed raw-position table in five cells after the ordinary searchable header. Inserting a key whose discrepancy bit already has a column loads the node through its pointer, computes the insertion, and writes back both headers.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_9e.hex_db.Def_DynStrings_Supplement_FusionPreparedInsert
import Definitions.hex_b2.hex_f2.Def_DynStrings_Supplement_FusionHeapQueries

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Capacity of each allocated block, independently of its contents. -/
def blockSizes {w : ℕ} (m : Mem w) (addr : ℕ) : Option ℕ :=
  (m.heap addr).map Block.size

/-- Decode a rank's slot and load its full key. Input registers 0, 1, 2,
and 3 hold the zero-based rank, packed slot list, width, and block pointer. -/
def readSlottedKey : Program :=
  [.bin .mul 4 0 2, .bin .shr 4 1 4, .const 5 1, .bin .shl 6 5 2,
   .bin .sub 6 6 5, .bin .and 4 4 6, .load 0 3 4, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Translate the matcher's one-based row index to a full key. Register 8
retains the original row index for an exact lookup result. -/
def loadSlotWitness : Program :=
  [.mov 8 0, .const 7 1, .bin .sub 0 0 7, .mov 1 33, .mov 2 34, .mov 3 29, .halt]

def slotWitnessStages : List Program := [loadSlotWitness, readSlottedKey]

def readSlotWitness : Program := linkSequence 31 0 slotWitnessStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Given the loaded witness key, form the second match query and record
which side of the split the original query is on. -/
def adjustSlotRankQuery : Program :=
  [.const 1 1, .bin .ult 27 0 28, .bin .xor 6 28 0, .msb 6 6,
   .bnz 27 8, .bin .shr 28 28 6, .bin .shl 28 28 6, .halt,
   .bin .shl 7 1 6, .bin .sub 7 7 1, .bin .or 28 28 7, .halt]

def mutableRankStages : List Program :=
  matchStages ++ [readSlotWitness, adjustSlotRankQuery] ++ matchStages ++ [finishRank]

def rankSlottedNode : Program := linkSequence 31 0 mutableRankStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def saveInsertWitness : Program := [.mov 36 28, .mov 37 0, .mov 38 8, .halt]

/-- Save the strict insertion rank, determine the raw discrepancy bit,
and extract both branch directions and the prior significance bit. -/
def finishInsertNomination : Program :=
  [.mov 39 0, .bin .xor 35 36 37, .msb 35 35,
   .bin .shr 5 36 35, .bin .shr 6 37 35, .bin .shr 7 26 35, .const 3 1,
   .bin .and 5 5 3, .bin .and 6 6 3, .bin .and 7 7 3, .bin .sub 38 38 3, .halt]

def insertionNominationStages : List Program :=
  matchStages ++ [readSlotWitness, saveInsertWitness, rankSlottedNode, finishInsertNomination]

def nominateFusionInsertion : Program := linkSequence 31 0 insertionNominationStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadPositionRank (src : ℕ) : Program :=
  [.mov 0 src, .mov 1 70, .mov 2 71, .mov 3 72, .mov 4 73, .halt]

def positionRankStages (src : ℕ) : List Program := [loadPositionRank src, rankRows]

def rankRawPositions (src : ℕ) : Program := linkSequence 68 0 (positionRankStages src) ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def finishSlottedHeader : Program :=
  [.mov 29 27, .const 30 1, .const 31 1, .const 7 18, .load 33 8 7, .const 7 19, .load 34 8 7, .halt]

def loadSlottedNodeStages : List Program := loadHeaderCells 10 0 18 ++ [finishSlottedHeader]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Derive the packed row and slot offsets, prefix cutoff, and row count
from the actual witness index, strict rank, column rank, and old matrices. -/
def prepareRuntimeRowInsert : Program :=
  [.const 7 1, .mov 13 22, .mov 14 21, .bin .mul 15 38 25, .mov 16 25,
   .mov 17 77, .mov 18 81, .mov 19 80, .mov 20 23, .mov 21 24, .bin .add 22 17 7,
   .bin .sub 23 16 22, .mov 24 82, .bin .mul 25 39 16, .bin .mul 63 39 59,
   .msb 65 21, .bin .add 65 65 7, .bin .udiv 65 65 16, .mov 66 16, .mov 67 20, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def insertPreparedNodeExistingColumn : Program := runPreparedNodeInsert insertFusionRows

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- A physical slot may be used exactly when its bit is set. High bits
outside the allocated capacity are zero. -/
structure SlotAvailability (capacity mask : ℕ) (slots : List ℕ) : Prop where
  fits : mask < 2 ^ capacity
  liveFits : ∀ i ∈ slots, i < capacity
  free : ∀ i < capacity, mask.testBit i = true ↔ i ∉ slots

/-- A zero free mask returns flag zero. Otherwise return the highest
free slot and clear its bit, with flag one. -/
def takeFusionSlot : Program :=
  [.const 3 0, .bnz 0 3, .halt, .msb 1 0, .const 2 1, .bin .shl 2 2 1,
   .bin .xor 0 0 2, .const 3 1, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- In the mutable node the ordered columns list contains every bit of
the significance mask exactly once. -/
structure ProjectionLayout.Complete (L : ProjectionLayout) : Prop where
  sorted : L.positions.Pairwise (· < ·)
  bits : ∀ p, p ∈ L.positions ↔ L.mask.testBit p = true

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def stageWitnessProjection : Program := [.mov 81 5, .mov 82 6, .mov 28 37, .halt]

def saveWitnessProjection : Program := [.mov 80 0, .halt]

def stageSlotSelection : Program := [.mov 77 0, .mov 0 69, .halt]

def saveSelectedSlot : Program := [.mov 62 1, .mov 69 0, .halt]

def existingPlacementStages : List Program :=
  [stageWitnessProjection, projectKey, saveWitnessProjection, rankRawPositions 35,
    stageSlotSelection, takeFusionSlot, saveSelectedSlot]

def selectExistingPlacement : Program := linkSequence 68 0 existingPlacementStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def captureExistingInsertHeader : Program :=
  [.mov 40 10, .mov 41 11, .mov 42 12, .mov 43 13, .mov 44 14,
   .mov 45 15, .mov 46 16, .mov 47 17, .mov 48 18, .mov 49 19, .mov 50 20,
   .mov 56 26, .mov 57 29, .mov 59 34, .mov 60 8, .mov 61 28, .mov 64 33,
   .const 32 1, .const 68 1, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def insertExistingRuntimeStages : List Program :=
  [captureExistingInsertHeader, nominateFusionInsertion, selectExistingPlacement,
    prepareRuntimeRowInsert, insertPreparedNodeExistingColumn]

def insertExistingRuntime : Program := linkSequence 83 0 insertExistingRuntimeStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The five insertion cells follow the header read by ordinary queries.
The same packed position list supplies the column and block ranks. -/
structure InsertionHeader {w : ℕ} (head : Block w) (positions : List ℕ)
    (posWidth mask : ℕ) : Prop where
  size : 25 ≤ head.size
  owned : head.callerOwned = false
  freeMask : head.data 20 = .word (BitVec.ofNat w mask)
  rawPositions : head.data 21 = .word (BitVec.ofNat w (pack posWidth positions))
  rawRepeat : head.data 22 = .word (BitVec.ofNat w (ones posWidth positions.length))
  rawGuard : head.data 23 = .word (BitVec.ofNat w (guards posWidth positions.length))
  rawWidth : head.data 24 = .word (BitVec.ofNat w posWidth)

/-- The representation used by queries and by repeated insertions. -/
structure InsertionHeapNode {w : ℕ} (m : Mem w) (addr keyAddr : ℕ) (L : ProjectionLayout)
    (keys slots : List ℕ) (r s posWidth cap mask : ℕ) (head : Block w) : Prop where
  node : SlottedHeapNode m addr keyAddr L keys slots r s head
  aux : InsertionHeader head L.positions posWidth mask
  keyCapacity : ∃ block, m.heap keyAddr = some block ∧ cap ≤ block.size
  free : SlotAvailability cap mask slots

def loadInsertionHeader : Program :=
  [.const 7 20, .load 69 8 7, .const 7 21, .load 70 8 7, .const 7 22, .load 71 8 7,
   .const 7 23, .load 72 8 7, .const 7 24, .load 73 8 7, .const 83 1, .halt]

/-- Persist the new free-slot bitmap after a successful insertion. -/
def storeInsertionFreeMask : Program := [.const 7 20, .store 85 7 69, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def initialiseHeapInsertion : Program := [.mov 85 8, .const 84 1, .const 32 1]

def existingHeapInsertionStages : List Program :=
  loadSlottedNodeStages ++ [loadInsertionHeader, insertExistingRuntime, storeInsertionFreeMask]

def insertHeapExistingColumn : Program :=
  initialiseHeapInsertion ++ linkSequence 84 3 existingHeapInsertionStages ++ [.halt]

end DynStrings.Supplement.FusionFields


