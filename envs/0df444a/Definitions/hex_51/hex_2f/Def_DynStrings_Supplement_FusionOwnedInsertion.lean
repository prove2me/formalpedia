-- Prove2me | Definitions.hex_51.hex_2f.Def_DynStrings_Supplement_FusionOwnedInsertion
-- name    : DynStrings_Supplement_FusionOwnedInsertion
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T13:28:32.605014+00:00
-- url     : https://prove2.me/theorems/512f744c-89fe-532b-90bd-19d10beaf691
-- title:
--   Writable balanced fusion-tree insertion
-- statement:
--   Definitions for executable fusion-tree insertion with room, including the writable leaf invariant, storage ownership, and the linked Word-RAM program.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_63.hex_75.Def_DynStrings_Supplement_FusionEditPath
import Definitions.hex_a4.hex_c3.Def_DynStrings_Supplement_FusionHeapInsertNovel

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadedInsertNominationStages : List Program :=
  [captureExistingInsertHeader, nominateFusionInsertion]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def insertExistingTailStages : List Program :=
  [selectExistingPlacement, prepareRuntimeRowInsert, insertPreparedNodeExistingColumn]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def insertNovelTailStages : List Program :=
  [placeNovelColumn, prepareRuntimeRowInsert, insertPreparedNodeNewColumn, storeInsertionHeader]

def insertNovelTail : Program := linkSequence 83 0 insertNovelTailStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def commitExistingTailStages : List Program := insertExistingTailStages ++ [storeInsertionFreeMask]

def commitExistingTail : Program := linkSequence 83 0 commitExistingTailStages ++ [.halt]

def insertLoadedFusionNode : Program :=
  let nominate := linkSequence 83 0 loadedInsertNominationStages
  nominate ++ dispatchFragments nominate.length 7 insertNovelTail commitExistingTail

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def heapInsertionStages : List Program :=
  loadSlottedNodeStages ++ [loadInsertionHeader, loadProjectionSelectors, insertLoadedFusionNode]

def insertHeapFusionNode : Program :=
  initialiseHeapInsertion ++ linkSequence 84 3 heapInsertionStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def clearSingletonRows : Program := [.const 0 0, .const 1 0, .halt]

def loadEmptyInsertBitmap : Program := [.mov 0 69, .halt]

def stageSingletonInsertion : Program :=
  [.mov 62 1, .mov 69 0, .const 63 0, .const 65 0, .mov 66 25, .const 67 0, .halt]

def insertPreparedSingleton : Program := runPreparedNodeInsert clearSingletonRows

def emptyInsertionStages : List Program :=
  [captureExistingInsertHeader, loadEmptyInsertBitmap, takeFusionSlot, stageSingletonInsertion,
    insertPreparedSingleton, storeInsertionFreeMask]

def insertEmptyRuntime : Program := linkSequence 83 0 emptyInsertionStages ++ [.halt]

def emptyHeapInsertionStages : List Program :=
  loadSlottedNodeStages ++ [loadInsertionHeader, insertEmptyRuntime]

def insertHeapEmpty : Program :=
  initialiseHeapInsertion ++ linkSequence 84 3 emptyHeapInsertionStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionTrie

open Classical in
/-- The significant positions currently tested by the trie of a finite key set. -/
noncomputable def liveColumns (keys : Finset ℕ) : Finset ℕ :=
  keys.biUnion (fun key => (keys.erase key).image (branchBit key))

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- An exact significance mask uses precisely the trie columns that
still have a cared-for row. -/
def ExactColumnMask (L : ProjectionLayout) (keys : Finset ℕ) : Prop :=
  bitSupport L.mask = liveColumns keys

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Load the packed row guard. It is zero exactly when the node has no rows. -/
def loadHeapRowGuard : Program := [.const 7 14, .load 24 8 7]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def insertAnyHeapFusionNode : Program :=
  loadHeapRowGuard ++ dispatchFragments 2 24 insertHeapEmpty insertHeapFusionNode

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def stageClaimedPayload : Program := [.mov 10 201, .mov 3 62, .mov 11 202, .halt]

def payloadInsertionPrologue : Program := [.const 200 1]

def payloadInsertionStages : List Program := [insertAnyHeapFusionNode, stageClaimedPayload, writeFusionSlot]

def insertFusionPayload : Program :=
  payloadInsertionPrologue ++ linkSequence 200 1 payloadInsertionStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Capacities govern the static parameters and the largest dynamic word
that can be produced after inserting a key. -/
structure FusionNodeBudget (w : ℕ) (L : ProjectionLayout) (r posWidth width cap k : ℕ) : Prop where
  shiftChoices : 2 ≤ k
  selectorWidth : width ≤ w
  selectorFit : width * (k ^ 2 / 2) ≤ w
  selectorOffset : L.bitOffset ≤ width - 1
  shiftRange : k ^ 2 / 2 ≤ L.maxShift + 1
  positionWidth : 0 < posWidth
  positionWord : posWidth ≤ w
  positionFit : posWidth * cap ≤ w
  positionGuard : 2 * L.blockWidth * L.pairs < 2 ^ (posWidth - 1)
  factorFit : L.flagsWidth * cap ≤ w
  factorCount : cap ≤ L.flagsWidth
  rowWidth : cap < r

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

structure FusionLeafBlocks where
  head : ℕ
  keys : ℕ
  payloads : ℕ

def FusionLeafBlocks.writes (blocks : FusionLeafBlocks) : Finset ℕ :=
  {blocks.head, blocks.keys, blocks.payloads}

/-- The writable leaf retains the selector and availability cells, along
with the capacity bounds needed for later operations on the same blocks. -/
structure WritableFusionLeaf {w : ℕ} (m : Mem w) (entry : ℕ)
    (blocks : FusionLeafBlocks) (upper : ℕ) (rows : List (ℕ × Val w)) : Type where
  layout : ProjectionLayout
  head : Block w
  slots : List ℕ
  rowWidth : ℕ
  slotWidth : ℕ
  positionWidth : ℕ
  capacity : ℕ
  bitmap : ℕ
  selectorWidth : ℕ
  selectorSize : ℕ
  descriptor : FusionTreeDescriptor m entry blocks.head blocks.payloads false
  entrySeparate : entry ∉ blocks.writes
  keySeparate : blocks.keys ≠ blocks.head
  dataSeparate : blocks.payloads ≠ blocks.head
  payloadKeySeparate : blocks.payloads ≠ blocks.keys
  node : InsertionHeapNode m blocks.head blocks.keys layout (rows.map Prod.fst) slots
    rowWidth slotWidth positionWidth capacity bitmap head
  data : SlottedPayloadBlock m blocks.payloads slots (rows.map Prod.snd)
  payloadCapacity : ∃ B, m.heap blocks.payloads = some B ∧ capacity ≤ B.size
  valid : layout.Valid w
  complete : layout.Complete
  exactMask : ExactColumnMask layout (rows.map Prod.fst).toFinset
  selectors : ProjectionSelectorHeader head layout.flagsWidth selectorWidth (selectorSize ^ 2 / 2)
  budget : FusionNodeBudget w layout rowWidth positionWidth selectorWidth capacity selectorSize
  positiveCapacity : 0 < capacity
  slotWidthPositive : 0 < slotWidth
  capacityWord : capacity ≤ w
  capacitySlot : capacity ≤ 2 ^ slotWidth
  capacitySelector : capacity ≤ selectorSize
  rowBudget : rowWidth * capacity ≤ w
  slotBudget : slotWidth * capacity ≤ w
  sorted : (rows.map Prod.fst).Pairwise (· < ·)
  upperBound : ∀ item ∈ rows, item.1 ≤ upper
  span : upper < 2 ^ (2 * layout.blockWidth * layout.pairs)

def stageFusionLeafInsert : Program :=
  [.const 7 1, .load 8 150 7, .const 7 2, .load 201 150 7, .mov 28 151, .halt]

def leafInsertPrologue : Program := [.const 205 1]

def leafInsertStages : List Program := [stageFusionLeafInsert, insertFusionPayload]

def insertFusionLeaf : Program :=
  leafInsertPrologue ++ linkSequence 205 1 leafInsertStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def treeBranchBlocks {n : ℕ} (localBlocks : Finset ℕ) (childBlocks : Fin n → Finset ℕ) : Finset ℕ :=
  localBlocks ∪ (Finset.univ : Finset (Fin n)).biUnion childBlocks

/-- Writable leaves and disjoint branch ownership. The footprint lists
exactly the blocks assigned to a subtree, so distinct children can be
updated independently. -/
inductive FusionOwnedTree {w : ℕ} (m : Mem w) (b : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × Val w) → Finset ℕ → Prop where
  | leaf {entry upper : ℕ} {blocks : FusionLeafBlocks} {rows : List (ℕ × Val w)}
      (node : WritableFusionLeaf m entry blocks upper rows) :
      FusionOwnedTree m b entry 0 upper rows (insert entry blocks.writes)
  | branch {entry addr dataAddr upper height : ℕ} {fences : List ℕ}
      {children : List (ℕ × List (ℕ × Val w))}
      (desc : FusionTreeDescriptor m entry addr dataAddr true)
      (node : FusionSearchNode m addr dataAddr fences (children.map fun c => .ptr c.1))
      (lastFence : fences.getLast? = some upper) (aligned : children.length = fences.length)
      (enoughChildren : b ≤ children.length)
      (nonempty : ∀ j (hj : j < children.length), 0 < children[j].2.length)
      (ranges : ∀ j (hj : j < children.length), ∀ item ∈ children[j].2,
        item.1 ≤ fences[j]'(aligned ▸ hj) ∧ ∀ l (hl : l < j), fences[l]'(hl.trans (aligned ▸ hj)) < item.1)
      (childBlocks : Fin children.length → Finset ℕ)
      (separateLocal : ∀ i, Disjoint (childBlocks i) {entry, addr, node.keyAddr, dataAddr})
      (separateChildren : Pairwise fun i j => Disjoint (childBlocks i) (childBlocks j))
      (subtrees : ∀ i : Fin children.length,
        FusionOwnedTree m b children[i].1 height (fences[i]'(aligned ▸ i.isLt)) children[i].2 (childBlocks i)) :
      FusionOwnedTree m b entry (height + 1) upper (children.flatMap Prod.snd)
        (treeBranchBlocks {entry, addr, node.keyAddr, dataAddr} childBlocks)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def treeInsertAtRoomPrologue : Program := [.const 210 1]

def treeInsertAtRoomStages : List Program := [fusionTreeLookup, insertFusionLeaf]

def insertFusionTreeAtRoom : Program :=
  treeInsertAtRoomPrologue ++ linkSequence 210 1 treeInsertAtRoomStages ++ [.halt]

end DynStrings.Supplement.FusionFields


