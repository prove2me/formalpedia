-- Prove2me | Definitions.hex_9c.hex_4a.Def_DynStrings_Supplement_FusionLookup
-- name    : DynStrings_Supplement_FusionLookup
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T23:56:27.629328+00:00
-- url     : https://prove2.me/theorems/9c4abc86-9d40-546f-9732-e6ad4d7673e4
-- title:
--   Word-RAM layout and exact lookup for a prepared fusion node
-- statement:
--   A node stores two packed compressed-trie matrices, a full key array, and a packed projection descriptor. The machine masks a query, uses the three-multiplication projection, matches the row in the packed matrices, and confirms equality against the stored full key.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_c1.hex_11.Def_DynStrings_Supplement_FusionFields
import Definitions.hex_51.hex_7b.Def_DynStrings_Supplement_FusionTrie

namespace DynStrings.Supplement

open scoped BigOperators

/-- Relocate the absolute branches of a program fragment. Other
instructions are position independent. -/
def Instr.relocated (base : ℕ) : Instr → Instr
  | .bnz r pc => .bnz r (base + pc)
  | ins => ins

/-- A fragment returns by branching to its continuation in place of
halting. The caller reserves a register holding a nonzero word. -/
def Instr.linked (base returnReg continuation : ℕ) : Instr → Instr
  | .halt => .bnz returnReg continuation
  | ins => Instr.relocated base ins

end DynStrings.Supplement

namespace DynStrings.Supplement

open scoped BigOperators

/-- Assemble closed program fragments that have independent halting
contracts. Each explicit halt becomes a return to the next fragment. -/
def linkSequence (ret : ℕ) (base : ℕ) : List Program → Program
  | [] => []
  | code :: rest =>
    code.map (Instr.linked base ret (base + code.length)) ++
      linkSequence ret (base + code.length) rest

end DynStrings.Supplement

namespace DynStrings.Supplement

open scoped BigOperators

/-- Write consecutive word registers in increasing order. -/
def Mem.putWords {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) : Mem w :=
  match xs with
  | [] => m
  | x :: rest => (m.setReg start (.word (BitVec.ofNat w x))).putWords (start + 1) rest

end DynStrings.Supplement

namespace DynStrings.Supplement.FusionTrie

open scoped BigOperators

open FusionFields

/-- Small row representation obtained by reading bits in the chosen
column order, starting at the least significant end. -/
def project (positions : List ℕ) (bit : ℕ → Bool) : ℕ :=
  pack 1 (positions.map fun i => if bit i then 1 else 0)

/-- A common column order is valid for every row when it includes every
position where two stored keys branch. -/
def Covers (keys : Finset ℕ) (columns : List ℕ) : Prop :=
  ∀ key ∈ keys, ∀ i, Cares keys key i → i ∈ columns

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- Store the even and odd b-bit blocks side by side in 2b-bit fields. -/
def pairedBlocks (b count : ℕ) (even odd : ℕ → ℕ) : ℕ :=
  pack (2 * b) ((List.range count).map fun i => 2 ^ b * odd i + even i)

def evenBlockMask (b count : ℕ) : ℕ :=
  pack (2 * b) (List.replicate count (2 ^ b - 1))

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- Fixed multiplier that brings the low bit of field j into position j
of the selected field. -/
def collector (width count : ℕ) : ℕ :=
  ∑ j ∈ Finset.range count, 2 ^ (width * (count - 1 - j) + j)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- Pack significant bits from both parities of a masked input word.
The second packed word stores the block multipliers in reverse order. -/
def packMaskedBlocks : Program :=
  [.bin .and 6 0 2, .bin .and 7 1 2, .bin .mul 6 6 7,
   .bin .shr 0 0 3, .bin .shr 1 1 3, .bin .and 0 0 2, .bin .and 1 1 2,
   .bin .mul 0 0 1, .bin .add 0 6 0, .bin .shr 0 0 4, .bin .and 0 0 5, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- After the block-shift stage, project the selected positions using two
multiplications. The multiplier and mask for each stage are preloaded. -/
def reorderPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3,
   .bin .mul 0 0 4, .bin .shr 0 0 5, .bin .and 0 0 6, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- The set bits of a masked block or a packed collection of blocks. -/
def bitSupport (x : ℕ) : Finset ℕ := x.bitIndices.toFinset

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def blockBits (b x i : ℕ) : ℕ := (x >>> (b * i)) &&& (2 ^ b - 1)

def sparsePack (b n mask x : ℕ) (shift : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, blockBits b (x &&& mask) i <<< shift i

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- Ghost projection layout and the parameters represented by its
constant number of stored words. -/
structure ProjectionLayout where
  blockWidth : ℕ
  pairs : ℕ
  mask : ℕ
  shift : ℕ → ℕ
  maxShift : ℕ
  flagsWidth : ℕ
  bitOffset : ℕ
  positions : List ℕ

def ProjectionLayout.moved (L : ProjectionLayout) : List ℕ :=
  L.positions.map fun p => p % L.blockWidth + L.shift (p / L.blockWidth)

def ProjectionLayout.packed (L : ProjectionLayout) (x : ℕ) : ℕ :=
  sparsePack L.blockWidth (2 * L.pairs) L.mask x L.shift

def ProjectionLayout.firstWords (L : ProjectionLayout) : List ℕ :=
  [pairedBlocks L.blockWidth L.pairs
     (fun i => 2 ^ L.shift (2 * (L.pairs - 1 - i)))
     (fun i => 2 ^ L.shift (2 * (L.pairs - 1 - i) + 1)),
   evenBlockMask L.blockWidth L.pairs, L.blockWidth,
   2 * L.blockWidth * (L.pairs - 1), 2 ^ (2 * L.blockWidth) - 1]

def ProjectionLayout.secondWords (L : ProjectionLayout) : List ℕ :=
  [pack L.flagsWidth (L.moved.map fun p => 2 ^ (L.bitOffset - p)),
   L.bitOffset, ones L.flagsWidth L.positions.length, collector L.flagsWidth L.positions.length,
   L.flagsWidth * (L.positions.length - 1), 2 ^ L.positions.length - 1]

structure ProjectionLayout.Valid (L : ProjectionLayout) (w : ℕ) : Prop where
  block_pos : 0 < L.blockWidth
  pairs_pos : 0 < L.pairs
  input_fit : 2 * L.blockWidth * L.pairs ≤ w
  mask_fit : L.mask < 2 ^ (2 * L.blockWidth * L.pairs)
  shifts_fit : ∀ i < 2 * L.pairs, L.shift i ≤ L.maxShift
  maxShift_lt : L.maxShift < L.blockWidth
  carry_bound : L.pairs * ((2 ^ L.blockWidth - 1) * 2 ^ L.maxShift +
    (2 ^ L.blockWidth - 1) * 2 ^ L.maxShift) < 2 ^ (2 * L.blockWidth)
  support : ∀ p ∈ L.positions, p / L.blockWidth < 2 * L.pairs ∧ L.mask.testBit p = true
  disjoint : (↑(Finset.range (2 * L.pairs)) : Set ℕ).PairwiseDisjoint
    (fun i => bitSupport (blockBits L.blockWidth L.mask i <<< L.shift i))
  packed_fit : L.blockWidth + L.maxShift ≤ L.bitOffset
  offset_lt : L.bitOffset < L.flagsWidth
  scatter_fit : 2 * L.bitOffset ≤ L.flagsWidth
  flags_fit : L.flagsWidth ≤ w
  width_fit : L.flagsWidth * L.positions.length ≤ w
  count_fit : L.positions.length ≤ L.flagsWidth

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def WordBundle {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) : Prop :=
  ∀ i (hi : i < xs.length), m.regs (start + i) = .word (BitVec.ofNat w xs[i])

/-- The high registers hold the two projection parameter bundles and
the original query. Register 30 is reserved for fragment returns. -/
structure ProjectionReady {w : ℕ} (m : Mem w) (L : ProjectionLayout) (x : ℕ) : Prop where
  first : WordBundle m 10 L.firstWords
  second : WordBundle m 15 L.secondWords
  mask : m.regs 26 = .word (BitVec.ofNat w L.mask)
  input : m.regs 28 = .word (BitVec.ofNat w x)
  ret : m.regs 30 ≠ .word 0

def loadFirstProjection : Program :=
  [.bin .and 0 28 26, .mov 1 10, .mov 2 11, .mov 3 12, .mov 4 13, .mov 5 14, .halt]

def loadSecondProjection : Program :=
  [.mov 1 15, .mov 2 16, .mov 3 17, .mov 4 18, .mov 5 19, .mov 6 20, .halt]

def projectionStages : List Program :=
  [loadFirstProjection, packMaskedBlocks, loadSecondProjection, reorderPackedBits]

/-- Mask and project a raw word using the constants from a fusion node.
The four stages leave the heap, allocator, and random cursor unchanged. -/
def projectKey : Program := linkSequence 30 0 projectionStages ++ [.halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- The uncompressed word for every live row is stored in a heap block.
The block may have spare positions after the last live row. -/
structure KeyBlock {w : ℕ} (m : Mem w) (addr : ℕ) (keys : List ℕ) : Prop where
  contents : ∃ block, m.heap addr = some block ∧ keys.length ≤ block.size ∧
    ∀ i (hi : i < keys.length), block.data i = .word (BitVec.ofNat w keys[i])
  word_fit : ∀ key ∈ keys, key < 2 ^ w

/-- Zero denotes an absent key. A positive output is one plus the
index of an actual occurrence of the uncompressed query. -/
def LookupAnswer {w : ℕ} (keys : List ℕ) (query : ℕ) (out : Val w) : Prop :=
  (query ∉ keys ∧ out = .word 0) ∨
    ∃ (i : ℕ) (hi : i < keys.length), keys[i] = query ∧ out = .word (BitVec.ofNat w (i + 1))

/-- Given a one-based candidate row, load its full key and confirm
equality with register 28. The key block pointer is in register 29. -/
def confirmRow : Program :=
  [.bnz 0 3, .const 0 0, .halt,
   .const 1 1, .bin .sub 2 0 1, .load 3 29 2, .eq 4 3 28,
   .bnz 4 10, .const 0 0, .halt, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

open Classical in
/-- The two row matrices and three fixed parameters of wildcard matching. -/
noncomputable def matchWords (keys columns : List ℕ) : List ℕ :=
  let r := columns.length + 1
  [pack r (keys.map fun key => FusionTrie.project columns key.testBit),
   pack r (keys.map fun key => FusionTrie.project columns fun i =>
     decide (FusionTrie.Cares keys.toFinset key i)),
   ones r keys.length, guards r keys.length, r]

/-- A node whose current row matrices and projection descriptor are
loaded, with its key array in the heap. -/
structure LookupReady {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys : List ℕ) (addr x : ℕ) : Prop where
  project : ProjectionReady m L x
  rows : WordBundle m 21 (matchWords keys L.positions)
  keyPointer : m.regs 29 = .ptr addr
  keyBlock : KeyBlock m addr keys
  outerReturn : m.regs 31 ≠ .word 0

def loadMatchRows : Program :=
  [.mov 1 21, .mov 2 22, .mov 3 23, .mov 4 24, .mov 5 25, .halt]

def lookupStages : List Program :=
  [projectKey, loadMatchRows, matchRows, confirmRow]

/-- Exact key lookup in a prepared fusion node. A matching compressed
row is checked by loading its original key before returning its index. -/
def lookupNode : Program := linkSequence 31 0 lookupStages ++ [.halt]

end DynStrings.Supplement.FusionFields


