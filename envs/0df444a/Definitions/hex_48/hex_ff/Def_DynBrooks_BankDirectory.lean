-- Prove2me | Definitions.hex_48.hex_ff.Def_DynBrooks_BankDirectory
-- name    : DynBrooks_BankDirectory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:13:06.499798+00:00
-- url     : https://prove2.me/theorems/48ffe239-43ed-562f-9149-f8935d541d5e
-- title:
--   An odd-address directory for compact sparse word-RAM banks
-- statement:
--   Every odd physical address is available to index a sparse word-RAM memory bank. Two consecutive virtual keys share the odd address obtained by setting their low bit. Its word is a page displacement. For compact page allocation, even addresses in a page provide two payload fields per named bank, with additional fields for heap back-pointers. Let $p(x)$ be the displacement read at that odd address. If the arena starts at offset $d$ and $b$ is the bank number, then the payload for $x$ is at $$p(x)+2(d+4b)+2(x\bmod 2).$$ The zero displacement refers to a reserved, initially zero sentinel page. The view relates every representable key of every bank to a physical memory word. An eight-instruction fetch and its prefix-by-prefix semantic and space contract are included.
-- source:
--   Original odd-address directory construction for the physical sparse bank implementation of word-RAM periodic rebuilding. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_79.hex_02.Def_DynBrooks_SparseBankMachine

namespace DynBrooks

/-- Two consecutive full-width keys share this odd physical directory address. -/
def directorySlot (key : ℕ) : ℕ := key ||| 1

/-- Payload lanes of one page are two even addresses apart. The other pair of
even lanes for this bank can store its heap back-pointers. Page zero is a sentinel. -/
def payloadLane (base bank : ℕ) : ℕ := 2*(base+4*bank)

def payloadAddress {w : ℕ} (mem : ℕ → BitVec w) (base bank key : ℕ) : ℕ :=
  (mem (directorySlot key)).toNat + payloadLane base bank + 2*(key%2)

/-- The physical address of every virtual payload is representable, and holds its
value. All physical registers allocated to the core lie below the sentinel page. -/
def BankPayloadView {w : ℕ} (base banks : ℕ) (c : Config w)
    (cells : (ℕ × ℕ) →₀ BitVec w) : Prop :=
  ∀ b < banks, ∀ k < 2^w, let a := payloadAddress c.mem base b k
    a < 2^w ∧ c.mem a = cells (b,k)

/-- Register 6 holds the unmodified full-width key and register 8 the chosen
bank's constant payload-lane address. Temporary registers are 0, 2 and 4. -/
def bankFetchBlock (dst : ℕ) : Program :=
  [.one 0, .bor 2 6 0, .load 2 2, .band 4 6 0, .add 4 4 4,
   .add 2 2 4, .add 2 2 8, .load dst 2]

/-- Every linked occurrence implements a physical sparse-bank read in exactly eight
instructions. All the banks retain their interpretations at every prefix. -/
def SparseFetchSpec : Prop :=
  ∀ (P : Program) (entry dst base banks bank : ℕ),
    (∀ i < 8, P[entry+i]? = (bankFetchBlock dst)[i]?) →
    10 ≤ dst → dst % 2 = 0 → dst < 2*base → bank < banks →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : Config w) (cells : (ℕ × ℕ) →₀ BitVec w),
    0 < w → c.pc = entry → (c.mem 8).toNat = payloadLane base bank →
    BankPayloadView base banks c cells →
    (run P ω c 8).mem dst = cells (bank,(c.mem 6).toNat) ∧
    ∀ z ≤ 8, let d := run P ω c z
      d.pc = entry+z ∧ BankPayloadView base banks d cells ∧
      (∀ a, a ≠ 0 → a ≠ 2 → a ≠ 4 → a ≠ dst → d.mem a = c.mem a) ∧
      d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      d.written ⊆ insert 0 (insert 2 (insert 4 (insert dst c.written))) ∧
      DynApproxIdx.Main.usedCells d ≤ DynApproxIdx.Main.usedCells c + 4

end DynBrooks


