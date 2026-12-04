-- Prove2me | Definitions.hex_ec.hex_7f.Def_DynStrings_Supplement_SparseArray
-- name    : DynStrings_Supplement_SparseArray
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T22:18:07.787481+00:00
-- url     : https://prove2.me/theorems/ec7f569a-16b9-56a0-8e2e-66366394b7cd
-- title:
--   Sparse-set array layout and Word-RAM routines
-- statement:
--   A lazily initialized array consists of a value array and dense and reverse index arrays. Two three-word descriptors hold the count of written entries, the default, and pointers to the arrays. Each index in the dense prefix has a backlink in the reverse array. The code exposes creation, reading, writing, and destruction in the defined Word-RAM model.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Appendix A.1, p. 59. Theorem 6.1 dictionary subroutine. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

namespace DynStrings.Supplement

/-- The first descriptor holds the count, value pointer, and a second
descriptor pointer. The second descriptor holds the dense and reverse
index pointers and the default value. Both fit even at width two. -/
structure SparseArray {w : ℕ} (m : Mem w) (root : ℕ) (capacity : BitVec w)
    (fallback : Val w) where
  metaAddr : ℕ
  valueAddr : ℕ
  denseAddr : ℕ
  reverseAddr : ℕ
  descriptor : Block w
  metadata : Block w
  values : Block w
  dense : Block w
  reverse : Block w
  count : BitVec w

namespace SparseArray

def loadable {w : ℕ} {m : Mem w} {root : ℕ} {capacity : BitVec w}
    {fallback : Val w} (A : SparseArray m root capacity fallback) : Prop :=
  m.heap root = some A.descriptor ∧ m.heap A.metaAddr = some A.metadata ∧
  m.heap A.valueAddr = some A.values ∧ m.heap A.denseAddr = some A.dense ∧
  m.heap A.reverseAddr = some A.reverse ∧
  A.descriptor.size = 3 ∧ A.metadata.size = 3 ∧
  A.values.size = capacity.toNat ∧ A.dense.size = capacity.toNat ∧
  A.reverse.size = capacity.toNat ∧ A.count.toNat ≤ capacity.toNat ∧
  A.descriptor.data 0 = .word A.count ∧ A.descriptor.data 1 = .ptr A.valueAddr ∧
  A.descriptor.data 2 = .ptr A.metaAddr ∧ A.metadata.data 0 = .ptr A.denseAddr ∧
  A.metadata.data 1 = .ptr A.reverseAddr ∧ A.metadata.data 2 = fallback

def Writable {w : ℕ} {m : Mem w} {root : ℕ} {capacity : BitVec w}
    {fallback : Val w} (A : SparseArray m root capacity fallback) : Prop :=
  A.loadable ∧ [root, A.metaAddr, A.valueAddr, A.denseAddr, A.reverseAddr].Nodup ∧
  A.descriptor.callerOwned = false ∧ A.metadata.callerOwned = false ∧
  A.values.callerOwned = false ∧
  A.dense.callerOwned = false ∧ A.reverse.callerOwned = false ∧
  (∀ i < capacity.toNat, ∃ p, A.reverse.data i = .word p)

def Present {w : ℕ} {m : Mem w} {root : ℕ} {capacity : BitVec w}
    {fallback : Val w} (A : SparseArray m root capacity fallback) (i : BitVec w) : Prop :=
  ∃ p : BitVec w, A.reverse.data i.toNat = .word p ∧ p.toNat < A.count.toNat ∧
    A.dense.data p.toNat = .word i

/-- Each slot in the occupied dense prefix stores an index whose reverse
pointer identifies that same slot. -/
def Packed {w : ℕ} {m : Mem w} {root : ℕ} {capacity : BitVec w}
    {fallback : Val w} (A : SparseArray m root capacity fallback) : Prop :=
  ∀ j < A.count.toNat, ∃ i : BitVec w, i.toNat < capacity.toNat ∧
    A.dense.data j = .word i ∧ A.reverse.data i.toNat = .word (BitVec.ofNat w j)

noncomputable def valueAt {w : ℕ} {m : Mem w} {root : ℕ} {capacity : BitVec w}
    {fallback : Val w} (A : SparseArray m root capacity fallback) (i : BitVec w) : Val w :=
  open Classical in if A.Present i then A.values.data i.toNat else fallback

end SparseArray

/-- Shared prefix. Registers 0 and 1 contain the descriptor pointer and
index. Register 2 is left available for an input value to write. -/
def sparseProbe : Program :=
  [ .const 3 0, .const 4 1, .const 5 2,
    .load 6 0 3, .load 7 0 4, .load 8 0 5,
    .load 9 8 3, .load 10 8 4, .load 11 10 1,
    .bin .ult 12 11 6, .bnz 12 13,
    .const 12 0, .bnz 4 15,
    .load 13 9 11, .eq 12 13 1 ]

/-- Return the current value or the default. -/
def sparseRead : Program :=
  sparseProbe ++ [.bnz 12 18, .load 0 8 5, .halt, .load 0 7 1, .halt]

/-- Overwrite an existing entry, or append a new index to the dense prefix
before storing its value. -/
def sparseWrite : Program :=
  sparseProbe ++
    [ .bnz 12 21, .store 9 6 1, .store 10 1 6,
      .bin .add 13 6 4, .store 0 3 13, .bnz 4 21,
      .store 7 1 2, .halt ]

/-- Allocate two descriptors and three uninitialized arrays. Register 0 is
the capacity and register 1 the default value. -/
def sparseCreate : Program :=
  [ .const 2 0, .const 3 1, .const 4 2, .const 5 3,
    .alloc 6 5, .alloc 7 5, .alloc 8 0, .alloc 9 0, .alloc 10 0,
    .store 6 2 2, .store 6 3 8, .store 6 4 7,
    .store 7 2 9, .store 7 3 10, .store 7 4 1, .mov 0 6, .halt ]

/-- Release the complete sparse array. Its five blocks contain no
resources owned by the array other than the indexed words themselves. -/
def sparseDestroy : Program :=
  [ .const 2 0, .const 3 1, .const 4 2,
    .load 5 0 3, .load 6 0 4, .load 7 6 2, .load 8 6 3,
    .free 5, .free 7, .free 8, .free 6, .free 0, .halt ]

end DynStrings.Supplement


