-- Prove2me | Definitions.hex_01.hex_f1.Def_DynApproxIdx_Main_UnsignedCompare
-- name    : DynApproxIdx_Main_UnsignedCompare
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T13:39:36.992522+00:00
-- url     : https://prove2.me/theorems/01f13be1-a77d-50b9-af5a-fb11b9043e02
-- title:
--   Word-RAM block for branching on unsigned keys
-- statement:
--   Let $x,y$ be memory cells holding unrestricted unsigned words on a $w$-bit word RAM. The machine supports modular subtraction, bitwise XOR and a branch on the sign bit. The seven-instruction comparison block has one scratch cell distinct from $x,y$, a configurable entry address, and two continuations for $x<y$ and $x\ge y$. Its specification records the chosen continuation, every intermediate program counter, and the memory contents and I/O frame at every prefix. With $t$ executed instructions and $S$ initially nonzero cells, the prescribed bounds are $$3\le t\le5,\qquad S_{\rm peak}\le S+1.$$
-- source:
--   Original machine-level implementation detail for comparing the full-width integer keys of the sparse simulated memories in the RAM implementation of periodic rebuilding. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_60.hex_b1.Def_DynApproxIdx_Main_Run

namespace DynApproxIdx.Main

open DynBrooks

/-- Compare the two unsigned memory words and branch to the specified link addresses.
The two inputs may coincide. Only the scratch cell may change. -/
def unsignedCompareBlock (entry x y scratch less ge : ℕ) : Program :=
  [.bxor scratch x y, .bltz scratch (entry + 5),
   .sub scratch x y, .bltz scratch less, .jmp ge,
   .bltz x ge, .jmp less]

/-- Every prefix preserves memory outside the scratch cell, the entire I/O state,
and all coin positions. The pre-exit program counters remain inside the block. -/
def UnsignedCompareSpec : Prop :=
  ∀ (P : Program) (entry x y scratch less ge : ℕ),
    (∀ i < 7, P[entry+i]? = (unsignedCompareBlock entry x y scratch less ge)[i]?) →
    x ≠ scratch → y ≠ scratch →
    ∀ (w : ℕ) (η : ℕ → BitVec w) (c : Config w), c.pc = entry →
    ∃ t, 3 ≤ t ∧ t ≤ 5 ∧
      (run P η c t).pc = (if (c.mem x).toNat < (c.mem y).toNat then less else ge) ∧
      (∀ z < t, entry ≤ (run P η c z).pc ∧ (run P η c z).pc < entry+7) ∧
      ∀ z ≤ t, let d := run P η c z
        (∀ i, i ≠ scratch → d.mem i = c.mem i) ∧
        d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
        d.written = (if z = 0 then c.written else insert scratch c.written) ∧
        usedCells d ≤ usedCells c + 1

end DynApproxIdx.Main


