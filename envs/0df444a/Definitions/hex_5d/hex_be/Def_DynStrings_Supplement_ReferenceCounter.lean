-- Prove2me | Definitions.hex_5d.hex_be.Def_DynStrings_Supplement_ReferenceCounter
-- name    : DynStrings_Supplement_ReferenceCounter
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T17:03:31.688216+00:00
-- url     : https://prove2.me/theorems/5dbe5609-f22e-5725-97a3-9fe65243877d
-- title:
--   Word-RAM programs for a four-word reference counter
-- statement:
--   Four successive cells of a writable block encode a reference count in little-endian base $2^w$. Release decrements the count and returns a zero flag. Retain increments the count in the same block.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Section 7.2. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_9c.hex_4a.Def_DynStrings_Supplement_FusionLookup

namespace DynStrings.Supplement

def decrementReferenceCount : Program :=
  [.const 4 1,
    .bin .ult 5 0 4, .bin .sub 0 0 4, .mov 4 5,
    .bin .ult 5 1 4, .bin .sub 1 1 4, .mov 4 5,
    .bin .ult 5 2 4, .bin .sub 2 2 4, .mov 4 5,
    .bin .ult 5 3 4, .bin .sub 3 3 4, .mov 4 5,
    .const 6 0, .bin .or 7 0 1, .bin .or 7 7 2, .bin .or 7 7 3, .eq 5 7 6, .halt]

def referenceCountValue {w : ℕ} (a b c d : BitVec w) : ℕ :=
  a.toNat + 2 ^ w * b.toNat + (2 ^ w) ^ 2 * c.toNat + (2 ^ w) ^ 3 * d.toNat

def complementReferenceCount : Program :=
  [.const 4 0, .const 5 1, .bin .sub 4 4 5, .bin .xor 0 0 4, .bin .xor 1 1 4,
    .bin .xor 2 2 4, .bin .xor 3 3 4, .halt]

def incrementReferencePrologue : Program := [.const 11 1]

def incrementReferenceStages : List Program :=
  [complementReferenceCount, decrementReferenceCount, complementReferenceCount]

def incrementReferenceCount : Program :=
  incrementReferencePrologue ++ linkSequence 11 1 incrementReferenceStages ++ [.halt]

def loadReferenceCount : Program :=
  [.const 9 0, .load 0 8 9, .const 9 1, .load 1 8 9, .const 9 2, .load 2 8 9, .const 9 3, .load 3 8 9, .halt]

def storeReferenceCount : Program :=
  [.const 9 0, .store 8 9 0, .const 9 1, .store 8 9 1,
    .const 9 2, .store 8 9 2, .const 9 3, .store 8 9 3, .halt]

def updateReferencePrologue : Program := [.const 10 1]

def updateReferenceStages (body : Program) : List Program := [loadReferenceCount, body, storeReferenceCount]

def updateReferenceCount (body : Program) : Program :=
  updateReferencePrologue ++ linkSequence 10 1 (updateReferenceStages body) ++ [.halt]

abbrev releaseReferenceCount : Program := updateReferenceCount decrementReferenceCount

abbrev retainReferenceCount : Program := updateReferenceCount incrementReferenceCount

def writeReferenceDigits {w : ℕ} (B : Block w) (a b c d : Val w) : Block w :=
  { B with data := Function.update (Function.update (Function.update (Function.update B.data 0 a) 1 b) 2 c) 3 d }

end DynStrings.Supplement


