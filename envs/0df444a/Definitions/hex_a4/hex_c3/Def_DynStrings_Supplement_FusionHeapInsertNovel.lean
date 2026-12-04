-- Prove2me | Definitions.hex_a4.hex_c3.Def_DynStrings_Supplement_FusionHeapInsertNovel
-- name    : DynStrings_Supplement_FusionHeapInsertNovel
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T07:24:41.629483+00:00
-- url     : https://prove2.me/theorems/a4c3f000-bc25-53c5-8777-04e5e10fa27b
-- title:
--   Heap insertion at a newly significant column and writeback
-- statement:
--   The node stores its packed positions and projection selector constants after the searchable header. The insertion program reads these cells through the node pointer for the case in which the key introduces a new significant position and the node has room.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_aa.hex_48.Def_DynStrings_Supplement_FusionHeapInsertExisting
import Definitions.hex_c7.hex_42.Def_DynStrings_Supplement_FusionRepair

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Isolate the selected interval, clear it in the original word, and
put the shifted interval back. Registers zero through three contain
the packed word, start bit, interval width in bits and shift amount. -/
def shiftPackedBand (right : Bool) : Program :=
  [.const 4 1, .bin .shl 5 4 2, .bin .sub 5 5 4, .bin .shl 5 5 1,
    .bin .and 6 0 5, .bin .xor 0 0 6, .bin (if right then .shr else .shl) 6 6 3,
    .bin .xor 0 0 6, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Produce the two raw bounds of the block containing the new bit.
The block number and raw offsets fit under the node's input-capacity bound. -/
def prepareBlockEndpoints : Program :=
  [.bin .udiv 74 35 22, .bin .mul 75 22 74, .bin .add 76 75 22, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Set the repeated low bits and guard bits for a packed word.
The field width and count are the two input registers. -/
def makeFieldMasks : Program :=
  [.const 2 1, .bin .mul 3 0 1, .bin .shl 3 2 3, .bin .sub 3 3 2,
   .bin .shl 4 2 0, .bin .sub 4 4 2, .bin .udiv 5 3 4, .bin .sub 6 0 2,
   .bin .shl 6 5 6, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def ProjectionLayout.addPosition (L : ProjectionLayout) (p : ℕ) : ProjectionLayout :=
  { L with positions := L.positions.orderedInsert (· ≤ ·) p }

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def storePositionRank (dst : ℕ) : Program := [.mov dst 0, .halt]

def finishPositionBand : Program := [.bin .sub 79 0 78, .halt]

def projectionBandStages : List Program :=
  [prepareBlockEndpoints, rankRawPositions 35, storePositionRank 77,
    rankRawPositions 75, storePositionRank 78, rankRawPositions 76, finishPositionBand]

def rankProjectionBand : Program := linkSequence 68 0 projectionBandStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Decode the old shift at the repair routine's saved physical offset. -/
def readOldProjectionShift : Program :=
  [.bin .shr 5 21 15, .const 6 1, .bin .shl 7 6 22, .bin .sub 7 7 6,
   .bin .and 5 5 7, .msb 90 5, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def rightBandPrefix : Program :=
  [.bin .mul 1 88 78, .bin .mul 2 88 79, .bin .ult 9 19 90, .bnz 9 14, .bin .sub 3 19 90]

def leftBandPrefix : Program := rightBandPrefix ++ shiftPackedBand true ++ [.bin .sub 3 90 19]

/-- At runtime choose the shift direction, scale the affected row
interval to bits, and repair all retained factors in that interval. -/
def repairRetainedProjectionFactors : Program := leftBandPrefix ++ shiftPackedBand false

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Construct the multiplier of the new raw position for the repaired
layout. The old factors are already in register zero. -/
def prepareNewProjectionFactor : Program :=
  [.bin .umod 5 35 86, .bin .add 5 5 19, .bin .sub 5 87 5, .const 6 1,
   .mov 0 0, .bin .mul 1 88 77, .mov 2 88, .bin .shl 3 6 5, .halt]

def insertNewFactorStages : List Program := [prepareNewProjectionFactor, insertPackedRow]

def insertNewProjectionFactor : Program := linkSequence 89 0 insertNewFactorStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def saveChangedShiftAndMask : Program := [.mov 40 0, .mov 56 16, .halt]

def loadRetainedFactors : Program := [.mov 0 45, .halt]

def saveNewFactorWord : Program := [.mov 45 0, .halt]

def novelFactorStages : List Program :=
  [repairProjection, saveChangedShiftAndMask, readOldProjectionShift, rankProjectionBand,
    loadRetainedFactors, repairRetainedProjectionFactors, insertNewProjectionFactor, saveNewFactorWord]

def repairNovelFactorWords : Program := linkSequence 91 0 novelFactorStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Recover the field count from the guard word, including an empty table.
Input registers 0 and 2 hold the guards and field width. -/
def countPackedFields : Program :=
  [.const 1 0, .bnz 0 3, .halt, .msb 1 0, .const 3 1, .bin .add 1 1 3,
   .bin .udiv 1 1 2, .halt]

def prepareRawColumnInsertion : Program :=
  [.mov 0 70, .bin .mul 1 73 77, .mov 2 73, .mov 3 35, .halt]

def insertRawColumnStages : List Program := [prepareRawColumnInsertion, insertPackedRow]

def insertRawColumn : Program := linkSequence 68 0 insertRawColumnStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadRawColumnCount : Program := [.mov 0 72, .mov 2 73, .halt]

def saveNextColumnCount : Program := [.const 4 1, .bin .add 92 1 4, .halt]

def loadNewPositionMasks : Program := [.mov 70 0, .mov 0 73, .mov 1 92, .halt]

def saveNewPositionMasks : Program := [.mov 71 5, .mov 72 6, .halt]

def extendPositionTableStages : List Program :=
  [loadRawColumnCount, countPackedFields, saveNextColumnCount, insertRawColumn,
    loadNewPositionMasks, makeFieldMasks, saveNewPositionMasks]

def extendPositionTable : Program := linkSequence 68 0 extendPositionTableStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Refresh the four projection words that depend on the number of
significant columns. Input registers 0 and 1 hold field width and count.
The fixed displacement and the reordered factors are supplied separately. -/
def refreshProjectionMetadata : Program :=
  [.const 2 1,
   .bin .mul 3 0 1, .bin .shl 3 2 3, .bin .sub 3 3 2,
   .bin .shl 4 2 0, .bin .sub 4 4 2, .bin .udiv 5 3 4,
   .bin .sub 6 0 2, .bin .mul 7 6 1, .bin .shl 7 2 7, .bin .sub 7 7 2,
   .bin .shl 8 2 6, .bin .sub 8 8 2, .bin .udiv 9 7 8,
   .bin .sub 10 1 2, .bin .shl 9 9 10, .bin .mul 10 0 10,
   .bin .shl 11 2 1, .bin .sub 11 11 2, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadProjectionCountConstants : Program := [.mov 0 88, .mov 1 92, .halt]

def saveProjectionCountConstants : Program := [.mov 47 5, .mov 48 9, .mov 49 10, .mov 50 11, .halt]

def novelDescriptorStages : List Program :=
  [repairNovelFactorWords, extendPositionTable, loadProjectionCountConstants,
    refreshProjectionMetadata, saveProjectionCountConstants]

def repairNovelProjectionDescriptor : Program := linkSequence 93 0 novelDescriptorStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Load the repaired projection words for the regular projector. -/
def loadStagedProjection : Program :=
  [.mov 10 40, .mov 11 41, .mov 12 42, .mov 13 43, .mov 14 44,
   .mov 15 45, .mov 16 46, .mov 17 47, .mov 18 48, .mov 19 49, .mov 20 50,
   .mov 26 56, .mov 28 37, .const 30 1, .halt]

def storeProjectedWitness : Program := [.mov 80 0, .halt]

def stagedWitnessStages : List Program := [loadStagedProjection, projectKey, storeProjectedWitness]

def projectRepairedWitness : Program := linkSequence 93 0 stagedWitnessStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Save the old row fields and both directions, and prepare the
repaired-layout registers. The number of block pairs is recovered from
the saved product offset and block width. -/
def prepareNovelDescriptor : Program :=
  [.mov 100 21, .mov 101 22, .mov 102 23, .mov 103 24, .mov 104 25,
   .mov 81 5, .mov 82 6, .mov 86 42, .mov 87 46,
   .mov 20 56, .mov 21 40, .mov 22 42,
   .const 1 2, .bin .mul 2 1 42, .bin .udiv 23 43 2, .const 3 1, .bin .add 23 23 3,
   .mov 24 35, .mov 25 41, .mov 26 43, .mov 27 44,
   .mov 28 95, .mov 29 96, .mov 30 97, .mov 31 98,
   .const 89 1, .const 91 1, .const 93 1, .const 33 1, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadNovelSlotMask : Program := [.mov 0 69, .halt]

/-- Save the chosen physical slot and restore the old row fields that
the projection repair used as scratch registers. -/
def finishNovelPlacement : Program :=
  [.mov 62 1, .mov 69 0, .mov 21 100, .mov 22 101, .mov 23 102,
   .mov 24 103, .mov 25 104, .halt]

def selectNovelSlotStages : List Program := [loadNovelSlotMask, takeFusionSlot, finishNovelPlacement]

def selectNovelSlot : Program := linkSequence 68 0 selectNovelSlotStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def novelPlacementStages : List Program :=
  [prepareNovelDescriptor, repairNovelProjectionDescriptor, projectRepairedWitness, selectNovelSlot]

def placeNovelColumn : Program := linkSequence 68 0 novelPlacementStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Commit the updated availability bitmap and packed position metadata
after inserting a newly significant column. -/
def storeInsertionHeader : Program :=
  [.const 7 20, .store 85 7 69, .const 7 21, .store 85 7 70, .const 7 22, .store 85 7 71,
   .const 7 23, .store 85 7 72, .const 7 24, .store 85 7 73, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Word bounds for a node with room for one more significant position. -/
structure NovelColumnSizing (w : ℕ) (L : ProjectionLayout) (r posWidth width k : ℕ) : Prop where
  capacity : 2 ≤ k
  selectorWidth : width ≤ w
  selectorFit : width * (k ^ 2 / 2) ≤ w
  selectorOffset : L.bitOffset ≤ width - 1
  shiftRange : k ^ 2 / 2 ≤ L.maxShift + 1
  positionWidth : 0 < posWidth
  positionWord : posWidth ≤ w
  positionFit : posWidth * (L.positions.length + 1) ≤ w
  positionGuard : 2 * L.blockWidth * L.pairs < 2 ^ (posWidth - 1)
  positionBound : ∀ p ∈ L.positions, p < 2 ^ (posWidth - 1)
  factorFit : L.flagsWidth * (L.positions.length + 1) ≤ w
  factorCount : L.positions.length + 1 ≤ L.flagsWidth
  rowWidth : L.positions.length + 1 < r

def insertNovelRuntimeStages : List Program :=
  [captureExistingInsertHeader, nominateFusionInsertion, placeNovelColumn,
    prepareRuntimeRowInsert, insertPreparedNodeNewColumn, storeInsertionHeader]

def insertNovelRuntime : Program := linkSequence 83 0 insertNovelRuntimeStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The last five header cells hold the immutable projection parameters
for the node's current capacity. -/
structure ProjectionSelectorHeader {w : ℕ} (head : Block w) (flagsWidth width count : ℕ) : Prop where
  size : 30 ≤ head.size
  flags : head.data 25 = .word (BitVec.ofNat w flagsWidth)
  widthWord : head.data 26 = .word (BitVec.ofNat w width)
  repeatWord : head.data 27 = .word (BitVec.ofNat w (ones width count))
  guardWord : head.data 28 = .word (BitVec.ofNat w (guards width count))
  weights : head.data 29 = .word (BitVec.ofNat w (shiftWeights width count))

def loadProjectionSelectors : Program :=
  [.const 7 25, .load 88 8 7, .const 7 26, .load 95 8 7, .const 7 27, .load 96 8 7,
   .const 7 28, .load 97 8 7, .const 7 29, .load 98 8 7, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def novelHeapInsertionStages : List Program :=
  loadSlottedNodeStages ++ [loadInsertionHeader, loadProjectionSelectors, insertNovelRuntime]

def insertHeapNovelColumn : Program :=
  initialiseHeapInsertion ++ linkSequence 84 3 novelHeapInsertionStages ++ [.halt]

end DynStrings.Supplement.FusionFields


