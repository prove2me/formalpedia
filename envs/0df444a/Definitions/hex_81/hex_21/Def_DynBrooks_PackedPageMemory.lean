-- Prove2me | Definitions.hex_81.hex_21.Def_DynBrooks_PackedPageMemory
-- name    : DynBrooks_PackedPageMemory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:32:12.514325+00:00
-- url     : https://prove2.me/theorems/81216f98-b346-5fb7-b9b4-3a069916b50a
-- title:
--   Compact directory page memory with independent heap and register lanes
-- statement:
--   Let $z$ be the total number of nonzero entries across a finite set of word-RAM banks. List the occupied odd directory addresses in any order, without repetition. The page number for an odd address is its one-based position in this list, with zero for an absent page. The physical memory uses odd addresses for page displacements and even addresses for registers and compact storage. For $r$ the row stride in even-word units, $d$ the register-prefix length and $b$ the bank, the two payload fields of row $i$ sit at $$2(d+ri+4b+p),\quad p\in\{0,1\}.$$ Other fields can store arbitrary auxiliary words in rows zero through $z$, including heap keys and positions. The sentinel payloads and all even storage after row $z$ are zero.
-- source:
--   Original explicit packed physical memory model for deterministic full-width bank keys. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_48.hex_ff.Def_DynBrooks_BankDirectory

namespace DynBrooks

/-- The order is the current compact physical order, so a deletion can move the
last page into an arbitrary vacant slot without changing the layout invariant. -/
def LiveDirectoryPages {w : ℕ} (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) : Prop :=
  pages.Nodup ∧ pages.toFinset = cells.support.image (fun p => directorySlot p.2)

/-- The physical displacement of a missing directory entry is zero. -/
def pageNumber (pages : List ℕ) (key : ℕ) : ℕ :=
  if key ∈ pages then pages.idxOf key + 1 else 0

/-- Exact ordinary RAM memory for a compact directory in any order. The register
and auxiliary words are supplied independently. Auxiliary lanes may hold reverse
heap positions and heap keys. The sentinel page never supplies a nonzero payload. -/
def packedPageMemory {w : ℕ} (base banks stride : ℕ) (pages : List ℕ)
    (cells : (ℕ × ℕ) →₀ BitVec w) (regs aux : ℕ → BitVec w) (a : ℕ) : BitVec w :=
  if a%2=1 then
    BitVec.ofNat w (2*stride*pageNumber pages a)
  else if a/2 < base then
    regs a
  else
    let j := a/2-base
    let i := j/stride
    let f := j%stride
    if i ≤ cells.support.card then
      if f/4 < banks ∧ f%4 < 2 then
        if i = 0 then 0 else
          match pages[i-1]? with
          | none => 0
          | some bucket => cells (f/4, 2*(bucket/2) + f%4)
      else aux a
    else 0

end DynBrooks


