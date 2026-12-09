-- Prove2me | Definitions.hex_28.hex_8b.Def_DynBrooks_RelocatePage
-- name    : DynBrooks_RelocatePage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:54:42.097267+00:00
-- url     : https://prove2.me/theorems/288ba709-f8b8-5309-9ea6-82d279b00011
-- title:
--   Physical compact-page relocation and odd directory repair
-- statement:
--   Compact memory pages occupy even physical addresses, while full-width odd addresses form the sparse directory. The relocation block copies $m$ consecutive even cells from the final page into a vacant page, erases those $m$ source cells and repairs two odd directory references. Distinct pages are disjoint and can occur in either address order. If the vacancy is the final page, the source and destination coincide and the block clears it. Three temporary registers are available; the other registers hold the stride, zero, two directory references and the replacement displacement. The unrolled block has $$5m+2$$ instructions. Its specification records successive cursor values, exact memory readback outside those temporaries, and prefix costs.
-- source:
--   Original physical packed-page relocation operation for a deterministic sparse-bank word RAM. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_48.hex_ff.Def_DynBrooks_BankDirectory

namespace DynBrooks

/-- Move a fixed number of page-owned even words, clear the former page, and
repair the two odd directory entries. Heap lanes following the page are untouched. -/
def relocatePageBlock : ℕ → Program
  | 0 => [.store 10 14,.store 12 8]
  | m+1 => [.load 0 2,.store 4 0,.store 2 8,.add 2 2 6,.add 4 4 6] ++ relocatePageBlock m

/-- Physical addresses belonging to m consecutive even slots of one page. -/
abbrev inPage (a start m : ℕ) : Prop := a%2=0 ∧ start ≤ a ∧ a < start+2*m

/-- Reading a relocated arena outside the three writable temporary registers. A
last-page deletion has identical source and destination and clears both directory aliases. -/
def relocatedRead {w : ℕ} (mem : ℕ → BitVec w) (src dst m moved retired : ℕ)
    (newOffset : BitVec w) (a : ℕ) : BitVec w :=
  if a=retired then 0 else if a=moved then newOffset else
  if inPage a src m then 0 else if inPage a dst m then mem (src+(a-dst)) else mem a

/-- A page has a source cursor in register 2, destination cursor in 4, stride two
in 6 and zero in 8. Registers 10 and 12 point to the moved and removed directory
slots; 14 contains the new offset. Both direction choices and identical pages are allowed. -/
def RelocatePageSpec : Prop :=
  ∀ (P : Program) (entry m : ℕ), (∀ i < 5*m+2, P[entry+i]? = (relocatePageBlock m)[i]?) →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : Config w) (src dst moved retired : ℕ),
      c.pc = entry → c.mem 2 = BitVec.ofNat w src → c.mem 4 = BitVec.ofNat w dst →
      c.mem 6 = BitVec.ofNat w 2 → c.mem 8 = 0 →
      (c.mem 10).toNat = moved → (c.mem 12).toNat = retired →
      moved%2=1 → retired%2=1 → 16 ≤ src → 16 ≤ dst → src%2=0 → dst%2=0 →
      src = dst ∨ src+2*m ≤ dst ∨ dst+2*m ≤ src →
      (∀ i < m, src+2*i < 2^w ∧ dst+2*i < 2^w) →
      let d := run P ω c (5*m+2)
      d.pc = entry+(5*m+2) ∧ d.mem 2 = BitVec.ofNat w (src+2*m) ∧
      d.mem 4 = BitVec.ofNat w (dst+2*m) ∧
      (∀ a, a ≠ 0 → a ≠ 2 → a ≠ 4 →
        d.mem a = relocatedRead c.mem src dst m moved retired (c.mem 14) a) ∧
      ∀ t ≤ 5*m+2, let u := run P ω c t
        u.input = c.input ∧ u.output = c.output ∧ u.coinPos = c.coinPos ∧
        DynApproxIdx.Main.usedCells u ≤ DynApproxIdx.Main.usedCells c + ((5*m+2 : ℕ) : ℕ∞)

end DynBrooks


