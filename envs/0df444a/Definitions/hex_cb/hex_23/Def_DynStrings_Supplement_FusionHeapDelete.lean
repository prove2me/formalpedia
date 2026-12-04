-- Prove2me | Definitions.hex_cb.hex_23.Def_DynStrings_Supplement_FusionHeapDelete
-- name    : DynStrings_Supplement_FusionHeapDelete
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T08:13:14.566895+00:00
-- url     : https://prove2.me/theorems/cb237c7b-9202-562f-b71a-172aeaa2463c
-- title:
--   Heap fusion-node deletion and writeback
-- statement:
--   The deletion program reads the packed positions, selector constants, keys, and slot bitmap from a heap fusion node. It removes the specified key and repairs its header.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_a4.hex_c3.Def_DynStrings_Supplement_FusionHeapInsertNovel

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def checkSlotWitness : Program :=
  [.eq 1 0 28, .bnz 1 4, .const 0 0, .halt, .mov 0 8, .halt]

def confirmSlotStages : List Program := [readSlotWitness, checkSlotWitness]

def confirmSlottedRow : Program :=
  [.bnz 0 2, .halt] ++ linkSequence 31 2 confirmSlotStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def saveDeletionRank : Program := [.const 7 1, .bin .sub 38 0 7, .halt]

def deletionNominationStages : List Program :=
  [projectKey, saveWitnessProjection, loadMatchRows, matchRows, confirmSlottedRow, saveDeletionRank]

def nominateFusionDeletion : Program := linkSequence 31 0 deletionNominationStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Decode and erase one packed field. Registers 0, 1 and 2 hold the
packed word, zero-based index and field width. The removed field is
returned in register 3 and the compacted word in register 0. -/
def readAndErasePackedField : Program :=
  [.bin .mul 1 1 2, .const 4 1,
   .bin .shl 5 4 1, .bin .sub 5 5 4, .bin .and 5 0 5,
   .bin .shr 3 0 1, .bin .shl 7 4 2, .bin .sub 7 7 4, .bin .and 3 3 7,
   .bin .add 6 1 2, .bin .shr 6 0 6, .bin .shl 6 6 1, .bin .add 0 6 5, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadEraseField (src index width : ℕ) : Program :=
  [.mov 0 src, .mov 1 index, .mov 2 width, .halt]

def saveEraseField (dst removed : ℕ) : Program :=
  [.mov dst 0, .mov removed 3, .halt]

def eraseSavedFieldStages (src index width dst removed : ℕ) : List Program :=
  [loadEraseField src index width, readAndErasePackedField, saveEraseField dst removed]

/-- Edit a field in a saved packed word, keeping the removed digit.
This entry point also serves the row, slot and projection tables. -/
def eraseSavedField (src index width dst removed : ℕ) : Program :=
  linkSequence 68 0 (eraseSavedFieldStages src index width dst removed) ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def releaseSavedSlot : Program :=
  [.const 0 1, .bin .shl 0 0 62, .bin .or 69 69 0, .halt]

def eraseNodeArraysStages : List Program :=
  [eraseSavedField 22 38 25 52 76, eraseSavedField 21 38 25 51 86,
   eraseSavedField 64 38 59 58 62, releaseSavedSlot]

def eraseNodeArrays : Program := linkSequence 83 0 eraseNodeArraysStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadSavedGuards (guard width : ℕ) : Program := [.mov 0 guard, .mov 2 width, .halt]

def decrementCount (dst : ℕ) : Program := [.const 4 1, .bin .sub dst 1 4, .halt]

def countAfterEraseStages (guard width dst : ℕ) : List Program :=
  [loadSavedGuards guard width, countPackedFields, decrementCount dst]

/-- Read the old field count and subtract the one field being erased.
This applies equally to the row matrix and raw significant-position table. -/
def countAfterErase (guard width dst : ℕ) : Program :=
  linkSequence 68 0 (countAfterEraseStages guard width dst) ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadMaskParameters (width count : ℕ) : Program := [.mov 0 width, .mov 1 count, .halt]

def saveFieldMasks (repeatReg guardReg : ℕ) : Program :=
  [.mov repeatReg 5, .mov guardReg 6, .halt]

def refreshSavedFieldMasksStages (width count repeatReg guardReg : ℕ) : List Program :=
  [loadMaskParameters width count, makeFieldMasks, saveFieldMasks repeatReg guardReg]

/-- Regenerate broadcast and guard words from the field width and count
already stored in registers. A count of zero yields two zero words. -/
def refreshSavedFieldMasks (width count repeatReg guardReg : ℕ) : Program :=
  linkSequence 68 0 (refreshSavedFieldMasksStages width count repeatReg guardReg) ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def saveErasedRowWidth : Program := [.mov 55 25, .halt]

def refreshErasedRowsStages : List Program :=
  [countAfterErase 24 25 65, refreshSavedFieldMasks 25 65 53 54, saveErasedRowWidth]

/-- Prepare the exact row count and the associated matching constants
for the survivor matrices. -/
def refreshErasedRows : Program := linkSequence 83 0 refreshErasedRowsStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The index of the first set bit from the right of a nonzero packed
word. For trie deletion the word is the deleted key's care row. -/
def readLowestSetBit : Program :=
  [.const 1 1, .bin .sub 2 0 1, .bin .xor 2 0 2, .msb 0 2, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def clearMarkedRows : Program :=
  [.bin .and 3 10 0, .bin .xor 2 10 3, .bin .and 3 1 0, .bin .xor 1 1 3, .halt]

def eraseParentFromRows : Program := linkSequence 12 0 [markPrefixRows, clearMarkedRows] ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadRemovedCare : Program := [.mov 0 76, .halt]

def prepareParentPatch : Program :=
  [.mov 77 0, .const 8 1, .bin .add 5 0 8, .bin .sub 7 55 5,
   .mov 0 80, .mov 1 51, .mov 2 52, .mov 3 53, .mov 4 54, .const 6 0,
   .mov 10 52, .const 11 0, .const 12 1, .halt]

def saveParentPatch : Program := [.mov 51 1, .mov 52 2, .halt]

def patchSavedDeletionRowsStages : List Program :=
  [loadRemovedCare, readLowestSetBit, prepareParentPatch, eraseParentFromRows, saveParentPatch]

def patchSavedDeletionRows : Program := linkSequence 83 0 patchSavedDeletionRowsStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadedDeletionPreparationStages : List Program :=
  [captureExistingInsertHeader, nominateFusionDeletion, eraseNodeArrays, refreshErasedRows]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Detect whether the selected column is used by any of the remaining
packed care rows. A zero result lets the caller remove the column. -/
def readColumnUse : Program :=
  [.const 5 1, .bin .shl 4 5 0, .bin .mul 4 4 3, .bin .and 0 2 4, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadSavedColumnUse : Program := [.mov 0 77, .mov 2 52, .mov 3 53, .halt]

def readSavedColumnUseStages : List Program := [loadSavedColumnUse, readColumnUse]

/-- Return zero exactly when the selected column has no care bits in
the staged rows. The caller may then erase this column. -/
def readSavedColumnUse : Program := linkSequence 83 0 readSavedColumnUseStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def restoreDeletionPointer : Program := [.mov 8 85, .halt]

def commitErasedNodeStages : List Program := [restoreDeletionPointer, commitSlottedHeader, storeInsertionHeader]

/-- Commit the staged survivor node and its position and slot metadata.
No full key needs to be moved or rewritten by deletion. -/
def commitErasedNode : Program := linkSequence 83 0 commitErasedNodeStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Erase a column across all packed rows of fixed padded width. Inputs
are the packed rows, column index and replicated unit digits. -/
def removePackedColumn : Program :=
  [.const 3 1, .bin .shl 4 3 1, .bin .sub 4 4 3, .bin .mul 4 4 2, .bin .and 5 0 4,
   .bin .add 6 1 3, .bin .shl 4 3 6, .bin .sub 4 4 3, .bin .mul 4 4 2, .bin .and 4 0 4,
   .bin .xor 0 0 4, .bin .shr 0 0 3, .bin .xor 0 5 0, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadMatrixColumn (src : ℕ) : Program :=
  [.mov 0 src, .mov 1 77, .mov 2 53, .halt]

def saveCompactedMatrix (dst : ℕ) : Program := [.mov dst 0, .halt]

def compactSavedMatrixStages (src : ℕ) : List Program :=
  [loadMatrixColumn src, removePackedColumn, saveCompactedMatrix src]

def compactSavedMatrix (src : ℕ) : Program :=
  linkSequence 68 0 (compactSavedMatrixStages src) ++ [.halt]

def closeSavedRowsStages : List Program := [compactSavedMatrix 51, compactSavedMatrix 52]

/-- Remove the selected column from both staged survivor matrices.
The physical row width and the row count remain fixed. -/
def closeSavedRows : Program := linkSequence 83 0 closeSavedRowsStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Run a standalone branch according to an operational flag register.
Every explicit halt in either branch remains a halt. -/
def dispatchFragments (base flag : ℕ) (zero nonzero : Program) : Program :=
  let begin := base + 1
  let jump := begin + zero.length
  [.bnz flag jump] ++ zero.map (Instr.relocated begin) ++ nonzero.map (Instr.relocated jump)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def zeroProjectionMetadata : Program :=
  [.const 5 0, .const 9 0, .const 10 0, .const 11 0, .halt]

/-- Refresh the count-dependent projection words, including the zero
columns of a node with at most one key. -/
def refreshProjectionMetadataAllowEmpty : Program :=
  dispatchFragments 0 1 zeroProjectionMetadata refreshProjectionMetadata

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def refreshRemovedProjectionStages : List Program :=
  [loadProjectionCountConstants, refreshProjectionMetadataAllowEmpty, saveProjectionCountConstants]

/-- Rebuild the count-dependent projection words after a column has
been removed. Register 92 holds the new count. -/
def refreshRemovedProjection : Program := linkSequence 93 0 refreshRemovedProjectionStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def clearDroppedSignificance : Program :=
  [.const 0 1, .bin .shl 0 0 75, .bin .xor 56 56 0, .halt]

def dropProjectionDescriptorStages : List Program :=
  [countAfterErase 72 73 92, eraseSavedField 70 77 73 70 75, eraseSavedField 45 77 88 45 90,
    clearDroppedSignificance, refreshSavedFieldMasks 73 92 71 72, refreshRemovedProjection]

def dropProjectionDescriptor : Program := linkSequence 93 0 dropProjectionDescriptorStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def commitPrunedDeletionStages : List Program :=
  [closeSavedRows, dropProjectionDescriptor, commitErasedNode]

/-- Commit a survivor node after removing an unused significant
column from the matrices and the projection descriptor. -/
def commitPrunedDeletion : Program := linkSequence 83 0 commitPrunedDeletionStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def nonemptyDeletionRepairStages : List Program := [patchSavedDeletionRows, readSavedColumnUse]

/-- Repair the surviving rows and branch on actual remaining care bits.
A column still in use stays in the descriptor. -/
def finishNonemptyDeletion : Program :=
  let pre := linkSequence 83 0 nonemptyDeletionRepairStages
  pre ++ dispatchFragments pre.length 0 commitPrunedDeletion commitErasedNode

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

open Classical in
/-- The significant positions currently tested by the trie of a finite key set. -/
noncomputable def liveColumns (keys : Finset ℕ) : Finset ℕ :=
  keys.biUnion (fun key => (keys.erase key).image (branchBit key))

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- An exact significance mask uses precisely the trie columns that
still have a cared-for row. -/
def ExactColumnMask (L : ProjectionLayout) (keys : Finset ℕ) : Prop :=
  bitSupport L.mask = liveColumns keys

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Delete an existing key from a loaded fusion node. The zero-survivor
case commits the empty matrices directly. Otherwise the machine repairs
the parent prefix and removes its column if no survivor tests it. -/
def deleteLoadedFusionNode : Program :=
  let pre := linkSequence 83 0 loadedDeletionPreparationStages
  pre ++ dispatchFragments pre.length 65 commitErasedNode finishNonemptyDeletion

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def initialiseHeapDeletion : Program := [.mov 85 8, .const 84 1, .const 93 1, .const 32 1]

def heapDeletionStages : List Program :=
  loadSlottedNodeStages ++ [loadInsertionHeader, loadProjectionSelectors, deleteLoadedFusionNode]

def deleteHeapFusionNode : Program :=
  initialiseHeapDeletion ++ linkSequence 84 4 heapDeletionStages ++ [.halt]

end DynStrings.Supplement.FusionFields


