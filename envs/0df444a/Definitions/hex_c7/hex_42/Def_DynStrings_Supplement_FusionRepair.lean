-- Prove2me | Definitions.hex_c7.hex_42.Def_DynStrings_Supplement_FusionRepair
-- name    : DynStrings_Supplement_FusionRepair
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T00:33:41.359642+00:00
-- url     : https://prove2.me/theorems/c742896f-8d22-528f-8e33-3904290072ce
-- title:
--   Word-RAM projection block repair
-- statement:
--   After adding a significant bit, the program recomputes a collision-free shift for its block. The representation uses a reversed-pair multiplier word and a significance mask. Registers supply the fixed descriptor parameters and return the revised word, mask and chosen shift.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_9c.hex_4a.Def_DynStrings_Supplement_FusionLookup

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- Overwrite one packed field. The input registers contain the word,
the field's bit offset, its width, and its replacement digit. -/
def replacePackedField : Program :=
  [.const 4 1, .bin .shl 5 4 2, .bin .sub 5 5 4,
   .bin .shr 6 0 1, .bin .and 6 6 5, .bin .xor 6 6 3,
   .bin .shl 6 6 1, .bin .xor 0 0 6, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- The multiplication word reverses the order of adjacent pairs of
blocks, keeping the two parities within each pair. -/
def reversedPairIndex (pairs i : ℕ) : ℕ :=
  2 * (pairs - 1 - i / 2) + i % 2

def shiftFields (pairs : ℕ) (weight : ℕ → ℕ) : List ℕ :=
  (List.range (2 * pairs)).map fun j => weight (reversedPairIndex pairs j)

def shiftWord (b n : ℕ) (weight : ℕ → ℕ) : ℕ := pack b (shiftFields n weight)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def projectionShiftWord (L : ProjectionLayout) : ℕ :=
  shiftWord L.blockWidth L.pairs (fun i => 2 ^ L.shift i)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- The constant for broadcasting a block into successively shifted
fields. Its ones are equally spaced at width plus one. -/
def shiftWeights (width count : ℕ) : ℕ :=
  pack width ((List.range count).map fun s => 2 ^ s)

/-- Compute every shifted candidate with one multiplication before
running the packed selector. -/
def makeShiftMasks : Program := [.bin .mul 2 8 9]

def findDisjointShift : Program :=
  makeShiftMasks ++ matchRows.map (Instr.relocated makeShiftMasks.length)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- Compute the block coordinates, the new significance mask and the
raw contents of its changed block. Stored parameters occupy registers
20, 22, 23 and 24. The result occupies registers 14 through 17. -/
def prepareProjectionRepair : Program :=
  [.const 1 1, .const 2 2,
   .bin .udiv 14 24 22, .bin .udiv 3 14 2, .bin .umod 4 14 2,
   .bin .sub 5 23 1, .bin .sub 5 5 3, .bin .mul 5 5 2, .bin .add 5 5 4,
   .bin .mul 15 22 5, .bin .shl 6 1 24, .bin .or 16 20 6,
   .bin .mul 7 22 14, .bin .shr 7 16 7, .bin .shl 8 1 22,
   .bin .sub 8 8 1, .bin .and 17 7 8, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- The constants of the existing descriptor, the new bit position,
and the fixed-width mask selector parameters occupy separate registers.
Every stage preserves registers 20 and above. -/
structure ProjectionRepairReady {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (p width count : ℕ) : Prop where
  mask : m.regs 20 = .word (BitVec.ofNat w L.mask)
  weights : m.regs 21 = .word (BitVec.ofNat w (projectionShiftWord L))
  blockWidth : m.regs 22 = .word (BitVec.ofNat w L.blockWidth)
  pairs : m.regs 23 = .word (BitVec.ofNat w L.pairs)
  newBit : m.regs 24 = .word (BitVec.ofNat w p)
  evenMask : m.regs 25 = .word (BitVec.ofNat w (evenBlockMask L.blockWidth L.pairs))
  productOffset : m.regs 26 = .word (BitVec.ofNat w (2 * L.blockWidth * (L.pairs - 1)))
  productMask : m.regs 27 = .word (BitVec.ofNat w (2 ^ (2 * L.blockWidth) - 1))
  selectorWidth : m.regs 28 = .word (BitVec.ofNat w width)
  selectorRepeat : m.regs 29 = .word (BitVec.ofNat w (ones width count))
  selectorGuard : m.regs 30 = .word (BitVec.ofNat w (guards width count))
  selectorWeights : m.regs 31 = .word (BitVec.ofNat w (shiftWeights width count))
  ret : m.regs 32 ≠ .word 0

def loadZeroMultiplier : Program := [.mov 0 21, .mov 1 15, .mov 2 22, .const 3 0, .halt]

def loadOutsidePacking : Program :=
  [.mov 18 0, .mov 0 20, .mov 1 18, .mov 2 25, .mov 3 22, .mov 4 26, .mov 5 27, .halt]

def outsideStages : List Program :=
  [prepareProjectionRepair, loadZeroMultiplier, replacePackedField, loadOutsidePacking, packMaskedBlocks]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def ProjectionLayout.reset (L : ProjectionLayout) (p s : ℕ) : ProjectionLayout :=
  { L with
    mask := L.mask ||| 2 ^ p
    shift := Function.update L.shift (p / L.blockWidth) s }

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def loadResetSelector : Program :=
  [.const 1 0, .mov 3 29, .mov 4 30, .mov 5 28, .mov 8 17, .mov 9 31, .halt]

def loadNewMultiplier : Program :=
  [.const 4 1, .bin .sub 19 0 4, .mov 0 21, .mov 1 15, .mov 2 22, .bin .shl 3 4 19, .halt]

def repairStages : List Program :=
  outsideStages ++ [loadResetSelector, findDisjointShift, loadNewMultiplier, replacePackedField]

/-- Repair one block when introducing a new significant bit. The
program returns the new multiplication word, mask, and selected shift. -/
def repairProjection : Program := linkSequence 32 0 repairStages ++ [.halt]

end DynStrings.Supplement.FusionFields


