-- Prove2me | Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM
-- name    : DynApproxIdx_Main_DirectQueryRAM
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:16:50.60594+00:00
-- url     : https://prove2.me/theorems/6436270c-3bb8-5fb3-806f-a106bb8b48f9
-- title:
--   Two counted word-RAM loops for constant-space direct queries
-- statement:
--   An embeddable eight-instruction RAM segment discards the next m pattern letters and then writes exactly q integers in decreasing order, from q−1 to zero. A missing direct-answer count delegates to the indexed or short-text query. The RAM contract tracks exact elapsed steps, absence of premature blocked reads, stack-free execution, memory footprint, unchanged trailing input and coin position.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, Query algorithm, p. 46 (PDF p. 48), lines 1881–91. Explicit instruction-level implementation for the published DynBrooks RAM.

import Definitions.hex_7c.hex_12.Def_DynApproxIdx_Main_WindowSearch

namespace DynApproxIdx.Main

/-- Two counted loops for the direct Section 9 queries. Registers 0,1 contain the
number of pattern letters to consume and number of answers to write. Register 2
contains one and register 3 receives discarded letters. Words after the pattern
are left pending. The answer order is decreasing and each start is written once. -/
def directStream (entry : ℕ) : DynBrooks.Program :=
  [.sub 0 0 2, .bltz 0 (entry+4), .read 3, .jmp entry,
   .sub 1 1 2, .bltz 1 (entry+8), .write 1, .jmp (entry+4)]

/-- Direct cases of the Section 9 front end. A present number q means that the
answer is the decreasing prefix q−1,...,0. An absent value calls for the local
edit search or the indexed query. -/
def directCount (k t m : ℕ) (κ : QKind) : Option ℕ :=
  match κ with
  | .oneH => if t < m then some 0 else if m ≤ k then some 1 else none
  | .allH => if t < m then some 0 else if m ≤ k then some (t-m+1) else none
  | .oneE => if t+k < m then some 0 else if m ≤ k then some 1 else none
  | .allE => if t+k < m then some 0 else if m ≤ k then some (t+1) else none

/-- Counted-loop contract inside an arbitrary host program. Until the exit it
never blocks on an empty read. Every intermediate memory cell outside registers
0,1,3 is untouched and the coin cursor is preserved. -/
def DirectStreamSpec : Prop :=
  ∀ (R : DynBrooks.Program) (entry : ℕ),
    (∀ i < 8, R[entry+i]? = (directStream entry)[i]?) →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : DynBrooks.Config w) (pat tail : List ℕ) (q : ℕ),
      0 < w → pat.length < 2^(w-1) → q < 2^(w-1) → c.pc = entry →
      c.mem 0 = BitVec.ofNat w pat.length → c.mem 1 = BitVec.ofNat w q → c.mem 2 = 1 →
      c.input = pat ++ tail →
      let time := 4*(pat.length+q)+4
      let d := DynBrooks.run R ω c time
      d.pc = entry+8 ∧ d.input = tail ∧ d.output = c.output ++ (List.range q).reverse ∧
        (∀ z < time, ¬ DynBrooks.IsCompleted R (DynBrooks.run R ω c z)) ∧
        ∀ z ≤ time, let h := DynBrooks.run R ω c z
          h.coinPos = c.coinPos ∧ (∀ r, r ≠ 0 → r ≠ 1 → r ≠ 3 → h.mem r = c.mem r) ∧
          usedCells h ≤ usedCells c + 3

end DynApproxIdx.Main


