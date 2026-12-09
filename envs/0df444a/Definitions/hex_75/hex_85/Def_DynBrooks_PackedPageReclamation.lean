-- Prove2me | Definitions.hex_75.hex_85.Def_DynBrooks_PackedPageReclamation
-- name    : DynBrooks_PackedPageReclamation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:49:55.447431+00:00
-- url     : https://prove2.me/theorems/75857f74-e329-59c6-8cfe-c7b312dc2a92
-- title:
--   Physical compact page reclamation and full directory semantics
-- statement:
--   Compact a packed page directory by dropping its last bucket and replacing a retired position by that bucket when it was elsewhere. The abstract part records the exact finite support, uniqueness, and every new physical displacement. The physical part concerns the already verified page-relocation block. Starting after the final payload in the retired bucket has been cleared, relocating the former last page and repairing the two directory words leaves the old virtual bank map unchanged and clears all page-owned words of the freed final row. An index already at the last position is included.
-- source:
--   Original page-reclamation invariant and physical semantics for packed sparse-bank storage. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_81.hex_21.Def_DynBrooks_PackedPageMemory
import Definitions.hex_28.hex_8b.Def_DynBrooks_RelocatePage

namespace DynBrooks

/-- Drop the last directory page and move its bucket into the retired zero-based
position. When the retired position was already the last one, set is out of bounds. -/
def compactPageOrder (pages : List ℕ) (i moved : ℕ) : List ℕ := pages.dropLast.set i moved

/-- Word address of page-owned even field f in the given one-based page row.
Row zero is a permanent zero-payload sentinel. -/
def packedPageField (base stride row f : ℕ) : ℕ := 2*(base+stride*row)+2*f

/-- Removing the last remaining payload from one page allows its directory entry
to be retired and the last page to be moved into the vacancy. The same block
works when the last page is the one retired. -/
def PackedPageReclamationSpec : Prop :=
  (∀ (pages : List ℕ) (r retired moved : ℕ), pages.Nodup → pages[r]?=some retired →
    pages[pages.length-1]?=some moved →
    let rest := compactPageOrder pages r moved
    rest.Nodup ∧ rest.toFinset=pages.toFinset.erase retired ∧
    ∀ k, pageNumber rest k =
      if k=retired then 0 else if k=moved then r+1 else pageNumber pages k) ∧
  ∀ (P : Program) (entry m : ℕ), (∀ i<5*m+2, P[entry+i]?=(relocatePageBlock m)[i]?) →
    ∀ (w base banks stride r retired moved : ℕ) (ω : ℕ → BitVec w) (c : Config w)
      (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ),
    let last := pages.length
    let src := packedPageField base stride last 0
    let dst := packedPageField base stride (r+1) 0
    let rest := compactPageOrder pages r moved
    16 ≤ base → 0 < stride → 4*banks ≤ m → m ≤ stride →
    2*(base+stride*(last+1))<2^w → pages.Nodup → pages[r]?=some retired →
    pages[last-1]?=some moved → retired%2=1 → moved%2=1 →
    c.pc=entry → c.mem 2=BitVec.ofNat w src → c.mem 4=BitVec.ofNat w dst →
    c.mem 6=BitVec.ofNat w 2 → c.mem 8=0 → (c.mem 10).toNat=moved →
    (c.mem 12).toNat=retired → c.mem 14=BitVec.ofNat w (2*stride*(r+1)) →
    BankPayloadView base banks c cells →
    (∀ k, (c.mem (directorySlot k)).toNat=2*stride*pageNumber pages (directorySlot k)) →
    (∀ b<banks, ∀ k, directorySlot k=retired → cells (b,k)=0) →
    (∀ b<banks, ∀ p<2, c.mem (payloadLane base b+2*p)=0) →
    let t := 5*m+2
    let d := run P ω c t
    d.pc=entry+t ∧ BankPayloadView base banks d cells ∧
    (∀ k, (d.mem (directorySlot k)).toNat=2*stride*pageNumber rest (directorySlot k)) ∧
    (∀ row f, f < m → d.mem (packedPageField base stride row f) =
      if row=last then 0 else if row=r+1 then c.mem (packedPageField base stride last f)
      else c.mem (packedPageField base stride row f)) ∧
    ∀ j≤t, let y := run P ω c j
      y.input=c.input ∧ y.output=c.output ∧ y.coinPos=c.coinPos ∧
      DynApproxIdx.Main.usedCells y ≤ DynApproxIdx.Main.usedCells c + (t : ℕ∞)

end DynBrooks


