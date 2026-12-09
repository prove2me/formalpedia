-- Prove2me | Definitions.hex_12.hex_b9.Def_DynBrooks_PackedPageAllocation
-- name    : DynBrooks_PackedPageAllocation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:34:26.425681+00:00
-- url     : https://prove2.me/theorems/12b983f1-a95f-5331-b03f-67a5436bbf89
-- title:
--   Capacity-guarded packed page allocation in the finite word RAM
-- statement:
--   The sparse-bank representation uses odd full-width directory addresses and dense even payload pages. This fourteen-instruction RAM block takes the two population counters, a fresh virtual key, the row displacement, and a capacity constant. The signed branch decides whether one more occupied cell fits. If it does, the block appends one physical page and preserves all previous virtual payloads. Otherwise it halts permanently. The assertion includes the bit-width-independent code, exact exits, every prefix's space and input/output frame, and the zero fields required of the next row in canonical memory.
-- source:
--   Original guarded finite-machine allocation for compact sparse-bank storage. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_81.hex_21.Def_DynBrooks_PackedPageMemory
import Definitions.hex_ac.hex_8a.Def_DynBrooks_BankStepEncoding

namespace DynBrooks

/-- Increase the occupied-cell count and allocate a missing odd directory page.
Registers 28 and 30 hold the global cell and page counts. Register 6 holds the
unmodified key. Register 12 contains the capacity constant, and 14 the
word displacement between consecutive page rows. The last instruction traps. -/
def allocatePackedPageBlock (entry done : ℕ) : Program :=
  [.one 0, .add 2 28 0, .add 4 2 0, .add 8 12 0, .mul 4 4 8, .add 4 4 12,
   .bltz 4 (entry+13), .add 28 28 0, .add 30 30 0, .mul 2 30 14, .bor 10 6 0,
   .store 10 2, .jmp done, .halt]

open Classical in
/-- At successful exit the page is allocated and ready to receive its first
nonzero value. Every old virtual cell still reads correctly, including all
banks and both parities sharing the newly allocated page. If the planned new
population fails capacity, the machine reaches a permanent halt first. -/
def PackedPageAllocationSpec : Prop :=
  (∀ (w base banks stride : ℕ) (pages : List ℕ) (cells : (ℕ × ℕ) →₀ BitVec w)
    (regs aux : ℕ → BitVec w), 0 < stride → 4*banks ≤ stride → ∀ b<banks, ∀ p<2,
    packedPageMemory base banks stride pages cells regs aux
      (2*stride*(pages.length+1)+payloadLane base b+2*p)=0) ∧
  ∀ (P : Program) (entry done : ℕ), (∀ i<14, P[entry+i]?=(allocatePackedPageBlock entry done)[i]?) →
    ∀ (w base banks stride E : ℕ) (ω : ℕ → BitVec w) (c : Config w)
      (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ),
    let z := cells.support.card
    let bucket := directorySlot (c.mem 6).toNat
    let S : Finset ℕ := {0,2,4,8,10,28,30,bucket}
    0 < w → 16 ≤ base → 0 < stride → 4*banks ≤ stride → max (2*base) (2*stride) ≤ E →
    c.pc = entry → c.mem 12 = BitVec.ofNat w E → c.mem 14=BitVec.ofNat w (2*stride) →
    c.mem 28=BitVec.ofNat w z → c.mem 30=BitVec.ofNat w pages.length →
    bankFits E w z → LiveDirectoryPages cells pages → bucket ∉ pages →
    BankPayloadView base banks c cells →
    (∀ k, (c.mem (directorySlot k)).toNat = 2*stride*pageNumber pages (directorySlot k)) →
    (∀ b<banks, ∀ p<2, c.mem (2*stride*(pages.length+1)+payloadLane base b+2*p)=0) →
    let t := if bankFits E w (z+1) then 13 else 7
    (∀ j<t, (run P ω c j).pc=entry+j) ∧
    (∀ j≤t, let d := run P ω c j
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      DynApproxIdx.Main.usedCells d ≤ DynApproxIdx.Main.usedCells c + (j : ℕ∞)) ∧
    (if bankFits E w (z+1) then
      let d := run P ω c t
      d.pc=done ∧ d.mem 28=BitVec.ofNat w (z+1) ∧ d.mem 30=BitVec.ofNat w (pages.length+1) ∧
      (∀ a∉S, d.mem a = c.mem a) ∧ BankPayloadView base banks d cells ∧
      ∀ k, (d.mem (directorySlot k)).toNat = 2*stride*pageNumber (pages++[bucket]) (directorySlot k)
    else
      (run P ω c t).pc=entry+13 ∧ (∀ j, run P ω c (t+j) = run P ω c t) ∧
      (∀ j, ¬IsCompleted P (run P ω c j)) ∧
      ∀ a∉({0,2,4,8} : Finset ℕ), (run P ω c t).mem a=c.mem a)

end DynBrooks


