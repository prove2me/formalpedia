-- Prove2me | Definitions.hex_9e.hex_db.Def_DynStrings_Supplement_FusionPreparedInsert
-- name    : DynStrings_Supplement_FusionPreparedInsert
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T02:31:51.624202+00:00
-- url     : https://prove2.me/theorems/9edb7398-d9f3-5746-836a-618b465979af
-- title:
--   Prepared fusion-node insertion and writeback
-- statement:
--   Starting with the supplied new projection descriptor, matched witness, insertion rank, and free physical slot, the program inserts the new column into the packed row matrices, writes the full key, and commits the new heap header for ordinary lookup and rank.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_bb.hex_af.Def_DynStrings_Supplement_FusionMatrixInsert

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The mutable node uses a fixed padded width and zero branch bits at
wildcards. This is the same layout produced by the row-update routines. -/
noncomputable def fixedMatchWords (keys columns : List ℕ) (r : ℕ) : List ℕ :=
  [pack r (keys.map (fun key => project columns (rowBranch keys.toFinset key))),
   pack r (keys.map (fun key => project columns (rowCare keys.toFinset key))),
   ones r keys.length, guards r keys.length, r]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Shift the suffix up one field and write the new field at the split.
Input registers hold the packed word, split bit, width, and new field. -/
def insertPackedRow : Program :=
  [.const 4 1, .bin .shl 5 4 1, .bin .sub 5 5 4, .bin .and 5 0 5,
   .bin .shr 6 0 1, .bin .shl 6 6 2, .bin .add 6 6 3, .bin .shl 6 6 1,
   .bin .add 0 6 5, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The rank-order entries are small slot indices. Full keys stay at
stable addresses, so inserting at an interior rank moves no full keys. -/
structure SlottedKeyBlock {w : ℕ} (m : Mem w) (addr : ℕ) (slots keys : List ℕ) : Prop where
  contents : ∃ block, m.heap addr = some block ∧ block.callerOwned = false ∧
    List.Forall₂ (fun slot key => slot < block.size ∧ block.data slot = .word (BitVec.ofNat w key)) slots keys
  distinct : slots.Nodup
  wordFit : ∀ key ∈ keys, key < 2 ^ w

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The mutable node stores its projection parameters and padded matrices
in the header, along with the full-key block pointer and rank-order slots. -/
structure SlottedHeapNode {w : ℕ} (m : Mem w) (addr keyAddr : ℕ) (L : ProjectionLayout)
    (keys slots : List ℕ) (r s : ℕ) (head : Block w) : Prop where
  header : m.heap addr = some head
  headerSize : 20 ≤ head.size
  firstWords : ∀ i (hi : i < L.firstWords.length), head.data i = .word (BitVec.ofNat w L.firstWords[i])
  secondWords : ∀ i (hi : i < L.secondWords.length), head.data (5 + i) = .word (BitVec.ofNat w L.secondWords[i])
  matchingWords : ∀ i (hi : i < (fixedMatchWords keys L.positions r).length),
    head.data (11 + i) = .word (BitVec.ofNat w (fixedMatchWords keys L.positions r)[i])
  mask : head.data 16 = .word (BitVec.ofNat w L.mask)
  pointer : head.data 17 = .ptr keyAddr
  slotWord : head.data 18 = .word (BitVec.ofNat w (pack s slots))
  slotWidth : head.data 19 = .word (BitVec.ofNat w s)
  keyBlock : SlottedKeyBlock m keyAddr slots keys

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Copy header cell i from the staged register 40+i. This handles
ordinary words and the full-key block's opaque pointer. -/
def commitHeaderCell (i : ℕ) : Program := [.const 7 i, .store 8 7 (40 + i), .halt]

def commitHeaderStages (i : ℕ) : ℕ → List Program
  | 0 => []
  | n + 1 => commitHeaderCell i :: commitHeaderStages (i + 1) n

def commitSlottedHeader : Program := linkSequence 32 0 (commitHeaderStages 0 20) ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

def writeFusionSlot : Program := [.store 10 3 11, .halt]

def insertSlottedKey : Program := linkSequence 12 0 [insertPackedRow, writeFusionSlot] ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Save the finished matrix pair and prepare the slot insertion.
The pointer to the full-key block is already staged for writeback. -/
def loadPreparedSlotInsertion : Program :=
  [.mov 51 1, .mov 52 0, .mov 10 57, .mov 11 61, .const 12 1,
   .mov 0 64, .mov 1 63, .mov 2 59, .mov 3 62, .halt]

/-- After the slot insert, stage its new slot word and update the row-size
constants. The old broadcast word gains one high bit. -/
def finishInsertionStaging : Program :=
  [.mov 58 0, .mov 8 60, .mov 55 66, .const 4 1, .bin .mul 5 65 66,
   .bin .shl 5 4 5, .bin .add 53 67 5, .bin .sub 6 66 4, .bin .shl 54 53 6, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- The immutable registers for the prepared update. The new projection
descriptor is staged here, while the row and slot programs supply the
remaining updated header fields. -/
structure NodeInsertReady {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (addr keyAddr query slot r s count offset slotWord : ℕ) : Prop where
  first : WordBundle m 40 L.firstWords
  second : WordBundle m 45 L.secondWords
  mask : m.regs 56 = .word (BitVec.ofNat w L.mask)
  keyPtr : m.regs 57 = .ptr keyAddr
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)
  headPtr : m.regs 60 = .ptr addr
  key : m.regs 61 = .word (BitVec.ofNat w query)
  slotIndex : m.regs 62 = .word (BitVec.ofNat w slot)
  splitOffset : m.regs 63 = .word (BitVec.ofNat w offset)
  oldSlots : m.regs 64 = .word (BitVec.ofNat w slotWord)
  rowCount : m.regs 65 = .word (BitVec.ofNat w count)
  rowWidth : m.regs 66 = .word (BitVec.ofNat w r)
  rowRepeat : m.regs 67 = .word (BitVec.ofNat w (ones r count))
  ret : m.regs 68 ≠ .word 0

def finishPreparedNodeInsertStages : List Program :=
  [loadPreparedSlotInsertion, insertSlottedKey, finishInsertionStaging, commitSlottedHeader]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Initial storage, capacity, and the registers shared by either
packed-row update. The split and projection repair are prepared inputs. -/
structure PreparedNodeInsert {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (lk hk ls hs : List ℕ) (addr keyAddr query slot r s : ℕ) : Prop where
  wordSize : 5 ≤ w
  header : ∃ head, m.heap addr = some head ∧ 20 ≤ head.size ∧ head.callerOwned = false
  separate : keyAddr ≠ addr
  keySlot : ∃ block, m.heap keyAddr = some block ∧ slot < block.size
  keyBlock : SlottedKeyBlock m keyAddr (ls ++ hs) (lk ++ hk)
  aligned : ls.length = lk.length
  unused : slot ∉ ls ++ hs
  keyFit : query < 2 ^ w
  slotWidth : 0 < s
  rowWidth : 0 < r
  allSlotsFit : s * (ls ++ slot :: hs).length ≤ w
  allRowsFit : r * (lk ++ query :: hk).length ≤ w
  leftSlotsFit : ∀ j ∈ ls, j < 2 ^ s
  rightSlotsFit : ∀ j ∈ hs, j < 2 ^ s
  slotFit : slot < 2 ^ s
  stage : NodeInsertReady m L addr keyAddr query slot r s (lk ++ hk).length
    (s * ls.length) (pack s (ls ++ hs))
  innerReturn : m.regs 32 ≠ .word 0

def runPreparedNodeInsert (updateRows : Program) : Program :=
  linkSequence 68 0 (updateRows :: finishPreparedNodeInsertStages) ++ [.halt]

def insertPreparedNodeNewColumn : Program := runPreparedNodeInsert insertFusionRowsNewColumn

end DynStrings.Supplement.FusionFields


