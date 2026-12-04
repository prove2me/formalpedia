-- Prove2me | Definitions.hex_c1.hex_11.Def_DynStrings_Supplement_FusionFields
-- name    : DynStrings_Supplement_FusionFields
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T23:20:16.161527+00:00
-- url     : https://prove2.me/theorems/c1113b63-99b1-561f-988e-6c5b623113d7
-- title:
--   Packed fields and guard-bit instructions
-- statement:
--   A word contains equally wide fields with a high guard bit in each field. The program broadcasts a query into each field, uses isolated subtraction and masking to mark matching fields, and extracts the last marked field with the most significant bit.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Section 2, Lemma 1, and Section 3.1. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

namespace DynStrings.Supplement.FusionFields

/-- Store equally wide fields from the low end of a word. The last bit
in each field is reserved for a carry guard. -/
def pack (width : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ width * pack width xs + x

def ones (width rows : ℕ) : ℕ := pack width (List.replicate rows 1)

def guards (width rows : ℕ) : ℕ :=
  pack width (List.replicate rows (2 ^ (width - 1)))

/-- A row matches when the query and the stored branch bits agree at
every cared-for bit. -/
def rowMatches (query branch care : ℕ) : Prop := ((query ^^^ branch) &&& care) = 0

instance (query branch care : ℕ) : Decidable (rowMatches query branch care) :=
  inferInstanceAs (Decidable (((query ^^^ branch) &&& care) = 0))

/-- The indicated row is present in both arrays and matches. -/
def rowMatchesAt (query : ℕ) (branches cares : List ℕ) (i : ℕ) : Prop :=
  ∃ b c : ℕ, branches[i]? = some b ∧ cares[i]? = some c ∧ rowMatches query b c

/-- Convert the last guard position into a one-based row number. -/
def selectedRow (width mask : ℕ) : ℕ :=
  if mask = 0 then 0 else mask.log2 / width + 1

/-- Select the highest active guard after the arithmetic has computed
the result mask. The continuation starts at the supplied instruction
address. -/
def finishRows (base widthReg maskReg : ℕ) : Program :=
  [.bnz maskReg (base + 3), .const 0 0, .halt,
   .msb 0 maskReg, .bin .udiv 0 0 widthReg, .const 7 1, .bin .add 0 0 7, .halt]

def matchRowsBody : Program :=
  [.bin .mul 6 0 3, .bin .xor 6 6 1, .bin .and 6 6 2,
   .bin .add 6 6 4, .bin .sub 6 6 3, .bin .xor 6 6 4, .bin .and 6 6 4]

/-- Return the highest matching row plus one, or zero if none matches.
Registers zero through five hold the query, packed branches, packed care
masks, the broadcast word, the guard word, and the field width. -/
def matchRows : Program := matchRowsBody ++ finishRows matchRowsBody.length 5 6

def rankRowsBody : Program :=
  [.bin .mul 6 0 2, .bin .add 7 3 1, .bin .sub 6 7 6,
   .bin .xor 6 6 3, .bin .and 6 6 3]

/-- Count the fields strictly below the query in a nondecreasing packed
array. The first five registers hold the query, packed keys, broadcast
word, guard word, and field width. -/
def rankRows : Program := rankRowsBody ++ finishRows rankRowsBody.length 4 6

end DynStrings.Supplement.FusionFields


