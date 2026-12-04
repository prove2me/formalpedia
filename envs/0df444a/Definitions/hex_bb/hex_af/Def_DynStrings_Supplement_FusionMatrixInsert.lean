-- Prove2me | Definitions.hex_bb.hex_af.Def_DynStrings_Supplement_FusionMatrixInsert
-- name    : DynStrings_Supplement_FusionMatrixInsert
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T01:05:27.884001+00:00
-- url     : https://prove2.me/theorems/bbaff43f-eb5f-5cae-9bfe-67f2b0557ccf
-- title:
--   Insert a significant column and a key into both fusion node matrices
-- statement:
--   A full packed matrix update inserts a previously absent significant position, obtains the new row from the old matched witness, patches the affected old rows, and inserts the new care and branch rows.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_b7.hex_57.Def_DynStrings_Supplement_FusionRowPatch

namespace DynStrings.Supplement.FusionTrie

open FusionFields

/-- Read the matched row from the two packed matrices, keep the part above
the pivot, and install the inserted key's own direction at the pivot. -/
def constructInsertedRow : Program :=
  [.const 6 1, .bin .shl 7 6 3, .bin .sub 7 7 6,
   .bin .shr 0 0 2, .bin .and 0 0 7, .bin .shr 1 1 2, .bin .and 1 1 7,
   .bin .shl 8 6 4, .bin .shl 9 8 6, .bin .sub 9 9 6,
   .bin .and 7 0 9, .bin .xor 0 0 7, .bin .and 7 1 9, .bin .xor 1 1 7,
   .bin .xor 0 8 0, .bin .mul 8 8 5, .bin .xor 1 8 1, .halt]

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

/-- Insert the same row index in the two packed matrices, sharing the
split mask. Registers 0 and 1 are the matrices, 2 is the field width,
3 is the split offset, and 4 and 5 are the new fields. -/
def insertBothRows : Program :=
  [.const 6 1, .bin .shl 7 6 3, .bin .sub 7 7 6, .bin .and 8 0 7, .bin .and 9 1 7,
   .bin .shr 0 0 3, .bin .shr 1 1 3, .bin .shl 0 0 2, .bin .shl 1 1 2,
   .bin .add 0 0 4, .bin .add 1 1 5, .bin .shl 0 0 3, .bin .shl 1 1 3,
   .bin .add 0 0 8, .bin .add 1 1 9, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

structure RowInsertionArgs where
  care : ℕ
  branch : ℕ
  witnessOffset : ℕ
  width : ℕ
  column : ℕ
  newDirection : ℕ
  projectedWitness : ℕ
  repeated : ℕ
  guard : ℕ
  cutoff : ℕ
  markerShift : ℕ
  witnessDirection : ℕ
  insertOffset : ℕ

def RowInsertionArgs.words (a : RowInsertionArgs) : List ℕ :=
  [a.care, a.branch, a.witnessOffset, a.width, a.column, a.newDirection,
    a.projectedWitness, a.repeated, a.guard, a.cutoff, a.markerShift, a.witnessDirection, a.insertOffset]

/-- The insertion uses thirteen input words and one nonzero return register.
The matrices already use the final significant-position order. -/
structure RowInsertionReady {w : ℕ} (m : Mem w) (a : RowInsertionArgs) : Prop where
  words : ∀ j (hj : j < a.words.length), m.regs (13 + j) = .word (BitVec.ofNat w a.words[j])
  ret : m.regs 32 ≠ .word 0

def loadRowConstructor : Program :=
  [.mov 0 13, .mov 1 14, .mov 2 15, .mov 3 16, .mov 4 17, .mov 5 18, .halt]

def loadOldRowPatch : Program :=
  [.mov 26 0, .mov 27 1, .mov 10 13, .mov 11 24, .const 12 1,
    .mov 0 19, .mov 1 14, .mov 2 13, .mov 3 20, .mov 4 21, .mov 5 22,
    .const 6 0, .mov 7 23, .halt]

def loadBothRows : Program :=
  [.mov 0 2, .mov 1 1, .mov 2 16, .mov 3 25, .mov 4 26, .mov 5 27, .halt]

def rowInsertionStages : List Program :=
  [loadRowConstructor, constructInsertedRow, loadOldRowPatch,
    patchExistingRows, loadBothRows, insertBothRows]

def insertFusionRows : Program := linkSequence 32 0 rowInsertionStages ++ [.halt]

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionTrie

open FusionFields

/-- Open a zero column simultaneously in both packed matrices.
The inputs are the old care and branch matrices, column index, and broadcast word. -/
def openFusionColumns : Program :=
  [.const 4 1, .bin .shl 5 4 2, .bin .sub 5 5 4, .bin .mul 5 5 3,
   .bin .and 6 0 5, .bin .and 7 1 5, .bin .xor 0 0 6, .bin .xor 1 1 7,
   .bin .shl 0 0 4, .bin .shl 1 1 4, .bin .xor 0 6 0, .bin .xor 1 7 1, .halt]

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionTrie

open FusionFields

def loadOpeningColumns : Program := [.mov 0 13, .mov 1 14, .mov 2 17, .mov 3 20, .halt]

def saveOpenedColumns : Program := [.mov 13 0, .mov 14 1, .halt]

def openAndInsertStages : List Program :=
  [loadOpeningColumns, openFusionColumns, saveOpenedColumns, insertFusionRows]

def insertFusionRowsNewColumn : Program := linkSequence 33 0 openAndInsertStages ++ [.halt]

noncomputable def makeRowInsertionArgs (keys : Finset ℕ) (rows cols resultCols : List ℕ) (query first r col i off : ℕ) :
    RowInsertionArgs :=
  ⟨pack r (rows.map (fun k => project cols (rowCare keys k))),
   pack r (rows.map (fun k => project cols (rowBranch keys k))),
   r * i, r, col, if query.testBit (branchBit query first) then 1 else 0,
   project resultCols first.testBit, ones r rows.length, guards r rows.length,
   col + 1, r - 1 - col, if first.testBit (branchBit query first) then 1 else 0, off⟩

end DynStrings.Supplement.FusionTrie


