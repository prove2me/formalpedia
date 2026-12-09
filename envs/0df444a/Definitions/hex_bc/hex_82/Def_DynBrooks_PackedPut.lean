-- Prove2me | Definitions.hex_bc.hex_82.Def_DynBrooks_PackedPut
-- name    : DynBrooks_PackedPut
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:03:36.233014+00:00
-- url     : https://prove2.me/theorems/bc8284fc-29ee-508f-9cf3-8d87ec638d9e
-- title:
--   Physical full-word store into an allocated sparse-bank page
-- statement:
--   The sparse-bank RAM stores arbitrary unsigned keys in a compact even arena and records displacement words at odd physical addresses. For a selected bank and full-width key with an allocated directory page, the physical put block computes its payload field, takes the new word from a register, and performs an ordinary indirect store. The field pointer stays available after the store. A valid payload view and the odd page-number representation specify the result as an exact update of the finite-support bank map, with $$t=8,\qquad S_{\rm peak}\le S+4.$$
-- source:
--   Original concrete RAM store for a full-width virtual memory bank, with address injectivity for represented compact pages. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_81.hex_21.Def_DynBrooks_PackedPageMemory

namespace DynBrooks

/-- Like directory fetch, but write the new payload from register 10. The computed
physical address is retained in register 2 for subsequent metadata operations. -/
def bankPayloadPutBlock : Program :=
  [.one 0, .bor 2 6 0, .load 2 2, .band 4 6 0, .add 4 4 4,
   .add 2 2 4, .add 2 2 8, .store 2 10]

/-- At every width, updating a field of an allocated page implements the exact
finite-support map update. A bucket that has just been allocated is allowed here. -/
def PackedPutSpec : Prop :=
  ∀ (P : Program) (entry base banks stride bank : ℕ) (pages : List ℕ),
    (∀ i < 8, P[entry+i]? = bankPayloadPutBlock[i]?) →
    5 < base → bank < banks → 4*banks ≤ stride →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : Config w) (cells : (ℕ × ℕ) →₀ BitVec w),
    0 < w → c.pc = entry → (c.mem 8).toNat = payloadLane base bank →
    BankPayloadView base banks c cells →
    (∀ k, (c.mem (directorySlot k)).toNat = 2*stride*pageNumber pages (directorySlot k)) →
    directorySlot (c.mem 6).toNat ∈ pages →
    let key := (c.mem 6).toNat
    let a := payloadAddress c.mem base bank key
    let d := run P ω c 8
    (d.mem 2).toNat = a ∧ d.mem a = c.mem 10 ∧
    BankPayloadView base banks d (cells.update (bank,key) (c.mem 10)) ∧
    (∀ z < 8, BankPayloadView base banks (run P ω c z) cells) ∧
    ∀ z ≤ 8, let s := run P ω c z
      s.pc = entry+z ∧ (∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ a → s.mem i = c.mem i) ∧
      s.input = c.input ∧ s.output = c.output ∧ s.coinPos = c.coinPos ∧
      DynApproxIdx.Main.usedCells s ≤ DynApproxIdx.Main.usedCells c + 4

end DynBrooks


