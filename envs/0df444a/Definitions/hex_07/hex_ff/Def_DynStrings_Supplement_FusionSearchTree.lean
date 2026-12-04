-- Prove2me | Definitions.hex_07.hex_ff.Def_DynStrings_Supplement_FusionSearchTree
-- name    : DynStrings_Supplement_FusionSearchTree
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T08:38:50.427586+00:00
-- url     : https://prove2.me/theorems/07ff74fc-d699-5213-b818-b3d4001b3a5b
-- title:
--   Balanced fusion-tree lookup and writeback
-- statement:
--   An internal node stores sorted upper fences and opaque child pointers. A leaf stores keys and their payloads. Three-cell descriptors let the search load either representation.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_aa.hex_48.Def_DynStrings_Supplement_FusionHeapInsertExisting

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def checkSlotWitness : Program :=
  [.eq 1 0 28, .bnz 1 4, .const 0 0, .halt, .mov 0 8, .halt]

def confirmSlotStages : List Program := [readSlotWitness, checkSlotWitness]

def confirmSlottedRow : Program :=
  [.bnz 0 2, .halt] ++ linkSequence 31 2 confirmSlotStages ++ [.halt]

def mutableLookupStages : List Program := matchStages ++ [confirmSlottedRow]

def lookupSlottedNode : Program := linkSequence 31 0 mutableLookupStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def querySlottedHeapNode (tail : Program) : Program :=
  [.const 32 1] ++ linkSequence 32 1 (loadSlottedNodeStages ++ [tail]) ++ [.halt]

def lookupSlottedHeapNode : Program := querySlottedHeapNode lookupSlottedNode

def rankSlottedHeapNode : Program := querySlottedHeapNode rankSlottedNode

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- A companion block uses the key node's slots to store arbitrary values,
including opaque pointers. A removed slot may retain its old contents. -/
structure SlottedPayloadBlock {w : ℕ} (m : Mem w) (addr : ℕ) (slots : List ℕ) (payloads : List (Val w)) : Prop where
  contents : ∃ block, m.heap addr = some block ∧ block.callerOwned = false ∧
    List.Forall₂ (fun slot payload => slot < block.size ∧ block.data slot = payload) slots payloads

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement

open FusionTrie

/-- Run a standalone branch according to an operational flag register.
Every explicit halt in either branch remains a halt. -/
def dispatchFragments (base flag : ℕ) (zero nonzero : Program) : Program :=
  let begin := base + 1
  let jump := begin + zero.length
  [.bnz flag jump] ++ zero.map (Instr.relocated begin) ++ nonzero.map (Instr.relocated jump)

end DynStrings.Supplement

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def preparePayloadRead : Program :=
  [.const 4 1, .mov 10 0, .bin .sub 0 0 4, .const 7 18, .load 1 85 7,
    .const 7 19, .load 2 85 7, .mov 3 89, .halt]

def returnPayloadRead : Program := [.mov 1 0, .mov 0 10, .halt]

def readFoundPayloadStages : List Program := [preparePayloadRead, readSlottedKey, returnPayloadRead]

def readFoundPayload : Program := linkSequence 100 0 readFoundPayloadStages ++ [.halt]

def absentPayload : Program := [.const 1 0, .halt]

def payloadLookupPrologue : Program := [.mov 85 8, .const 100 1]

def payloadLookupPrefix : Program :=
  payloadLookupPrologue ++ linkSequence 100 2 [lookupSlottedHeapNode]

def lookupFusionPayload : Program :=
  payloadLookupPrefix ++ dispatchFragments payloadLookupPrefix.length 0 absentPayload readFoundPayload

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The common query interface for a fusion node and its companion block.
At an internal node the payloads are child descriptor pointers. -/
structure FusionSearchNode {w : ℕ} (m : Mem w) (addr dataAddr : ℕ)
    (keys : List ℕ) (payloads : List (Val w)) : Type where
  layout : ProjectionLayout
  head : Block w
  slots : List ℕ
  keyAddr : ℕ
  rowWidth : ℕ
  slotWidth : ℕ
  valid : layout.Valid w
  node : SlottedHeapNode m addr keyAddr layout keys slots rowWidth slotWidth head
  payloadBlock : SlottedPayloadBlock m dataAddr slots payloads
  sorted : keys.Pairwise (· < ·)
  covers : Covers keys.toFinset layout.positions
  columnsFit : layout.positions.length < rowWidth
  rowWidthFit : rowWidth ≤ w
  rowsFit : rowWidth * keys.length ≤ w
  slotWidthPositive : 0 < slotWidth
  slotsFit : slotWidth * slots.length ≤ w
  slotBound : ∀ slot ∈ slots, slot < 2 ^ slotWidth

def routeFusionPrologue : Program := [.mov 85 8, .const 100 1]

def incrementFusionRank : Program := [.const 4 1, .bin .add 0 0 4, .halt]

def routeFusionStages : List Program := [rankSlottedHeapNode, incrementFusionRank, readFoundPayload]

def routeFusionNode : Program := routeFusionPrologue ++ linkSequence 100 2 routeFusionStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The entry pointer identifies a three-cell descriptor. It distinguishes
a leaf's value payloads from an internal node's child payloads. -/
structure FusionTreeDescriptor {w : ℕ} (m : Mem w) (entry head payload : ℕ) (internal : Bool) : Prop where
  cells : ∃ B, m.heap entry = some B ∧ 3 ≤ B.size ∧
    B.data 0 = .word (if internal then 1 else 0) ∧ B.data 1 = .ptr head ∧ B.data 2 = .ptr payload

/-- All children of an internal node have the same height. Its upper
fences describe consecutive disjoint ranges. The last fence is the
node's inherited upper bound, so every admissible query has a child. -/
inductive FusionTreeRep {w : ℕ} (m : Mem w) (minDegree : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × Val w) → Prop where
  | leaf {entry addr dataAddr upper : ℕ} {rows : List (ℕ × Val w)}
      (desc : FusionTreeDescriptor m entry addr dataAddr false)
      (node : FusionSearchNode m addr dataAddr (rows.map Prod.fst) (rows.map Prod.snd))
      (upperBound : ∀ item ∈ rows, item.1 ≤ upper) :
      FusionTreeRep m minDegree entry 0 upper rows
  | branch {entry addr dataAddr upper height : ℕ} {fences : List ℕ}
      {children : List (ℕ × List (ℕ × Val w))}
      (desc : FusionTreeDescriptor m entry addr dataAddr true)
      (node : FusionSearchNode m addr dataAddr fences (children.map fun c => .ptr c.1))
      (lastFence : fences.getLast? = some upper)
      (aligned : children.length = fences.length)
      (enoughChildren : minDegree ≤ children.length)
      (nonempty : ∀ j (hj : j < children.length), 0 < children[j].2.length)
      (ranges : ∀ j (hj : j < children.length), ∀ item ∈ children[j].2,
        item.1 ≤ fences[j]'(aligned ▸ hj) ∧ ∀ l (hl : l < j), fences[l]'(hl.trans (aligned ▸ hj)) < item.1)
      (subtrees : ∀ j (hj : j < children.length),
        FusionTreeRep m minDegree children[j].1 height (fences[j]'(aligned ▸ hj)) children[j].2) :
      FusionTreeRep m minDegree entry (height + 1) upper (children.flatMap Prod.snd)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def loadFusionTreeDescriptor : Program :=
  [.const 7 0, .load 152 150 7, .const 7 1, .load 8 150 7,
    .const 7 2, .load 89 150 7, .mov 28 151, .halt]

def fusionTreePrologue : Program := [.mov 151 28, .const 200 1]

def fusionTreeLoadedPrefix : Program :=
  fusionTreePrologue ++ linkSequence 200 2 [loadFusionTreeDescriptor]

def fusionTreeLeafPrefix : Program :=
  fusionTreeLoadedPrefix ++ [.bnz 152 (fusionTreeLoadedPrefix.length + 1 + lookupFusionPayload.length)]

def fusionTreeBranchPrefix : Program :=
  fusionTreeLeafPrefix ++ lookupFusionPayload.map (Instr.relocated fusionTreeLeafPrefix.length)

def fusionTreeRepeat : Program := [.mov 150 1, .bnz 200 2, .halt]

def fusionTreeLookup : Program :=
  fusionTreeBranchPrefix ++ routeFusionNode.map
    (Instr.linked fusionTreeBranchPrefix.length 200 (fusionTreeBranchPrefix.length + routeFusionNode.length)) ++
    fusionTreeRepeat

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- A zero flag means the key is absent. A successful answer returns
its word or pointer in register 1. -/
def FusionTreeAnswer {w : ℕ} (rows : List (ℕ × Val w)) (x : ℕ) (m : Mem w) : Prop :=
  ((∀ value, (x, value) ∉ rows) ∧ m.regs 0 = .word 0 ∧ m.regs 1 = .word 0) ∨
    ∃ value, (x, value) ∈ rows ∧ m.regs 0 ≠ .word 0 ∧ m.regs 1 = value

end DynStrings.Supplement.FusionFields


