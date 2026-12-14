-- Prove2me | Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
-- name    : CatalyticNC2_Trace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T08:45:22.429488+00:00
-- url     : https://prove2.me/theorems/b55d09d8-6a93-509b-a834-8e07670b3cf8
-- title:
--   The slab recursion as one sequence of primitive operations
-- statement:
--   This file flattens the recursive slab translators into a single sequence of primitive memory operations, which is the form a program without recursion executes.
--
--   1. **Primitive operations.** There are three kinds: the direct input scan $\mathsf{base}$; for a slab $s$ and a level $j$, the addition $\mathsf{pre}(s,j)$ made before a source call; and the addition $\mathsf{post}(s,j)$ made after it. With $Y$ the current content of the bank below level $j$ of slab $s$ and $R$ the current content of the buffer of slab $s$,
--   $$\mathsf{pre}(s,j):\ \text{bank }j\mathrel{+}=A_{s,j}(Y,0)+A_{s,j}(Y,R),\qquad\mathsf{post}(s,j):\ \text{bank }j\mathrel{+}=A_{s,j}(Y,R),$$
--   and $\mathsf{base}$ adds $h_0$ into the buffer of slab $1$ and counts one scan.
--
--   2. **The sequence of a slab.** The sequence of slab $0$ is the single operation $\mathsf{base}$. The sequence of slab $\ell+1$ consists of one block for each level $j$ of the full schedule, in order, and the block of $j$ is
--   $$\mathsf{pre}(\ell+1,j),\ \ \text{the sequence of slab }\ell,\ \ \mathsf{post}(\ell+1,j).$$
--
--   3. **Finding an operation by its position.** All blocks of slab $\ell+1$ have the same length $\mathrm{blk}$, the length of the sequence of slab $\ell$ plus $2$. The operation at position $i$ lies in block number $\lfloor i/\mathrm{blk}\rfloor$; offset $0$ is $\mathsf{pre}$, the last offset is $\mathsf{post}$, and an offset $r$ in between is position $r-1$ of the sequence of slab $\ell$.
--
--   The position of an operation is the packed step counter that the translators keep across source calls: its digits say, for each slab, which step of the schedule is in progress.
--
--   **Formalization Note** The post operation reads the bank below again at the time it runs, whereas the recursive definition reads it once before the source call; the two agree because source calls restore all banks.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8, Section 4, paragraph "Resources and uniformity" (suspended clean space across oracle calls) and p. 9, "Recursive slab oracles and accounting"

import Mathlib
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion

namespace CatalyticNC2

/-- The primitive operations of the recursive slab translators: the direct input
scan, and for slab `s` and level `j` the addition made before the source call
(`pre`) and the addition made after it (`post`). -/
inductive SlabPrim where
  | base
  | pre (s j : ℕ)
  | post (s j : ℕ)
  deriving DecidableEq

variable {U : Type*} [AddCommGroup U]

/-- The effect of one primitive operation on the memory. `base` adds `h0` into
`buf 1` and counts one scan. `pre s j` adds `A s j Y 0 + A s j Y R` into bank `j`
of slab `s`, and `post s j` adds `A s j Y R`, where `Y` is the current content of
the bank below level `j` of slab `s` and `R` the current content of `buf s`. -/
def applyPrim (d : ℕ) (A : ℕ → ℕ → U → U → U) (h0 : U) : SlabPrim → SlabMem U → SlabMem U
  | .base, m =>
    { m with buf := Function.update m.buf 1 (m.buf 1 + h0), calls := m.calls + 1 }
  | .pre s j, m =>
    m.addBank d s j
      (A s j (m.readBank d s (j - 1)) 0 + A s j (m.readBank d s (j - 1)) (m.buf s))
  | .post s j, m =>
    m.addBank d s j (A s j (m.readBank d s (j - 1)) (m.buf s))

/-- The sequence of primitive operations performed by the translator of slab `ℓ`:
a single scan for slab `0`; for slab `ℓ + 1`, for each level `j` of the full
schedule in order, `pre (ℓ+1) j`, then the whole sequence of slab `ℓ`, then
`post (ℓ+1) j`. -/
def slabTrace (d : ℕ) : ℕ → List SlabPrim
  | 0 => [.base]
  | ℓ + 1 =>
    (fullSchedule d).flatMap fun j =>
      .pre (ℓ + 1) j :: (slabTrace d ℓ ++ [.post (ℓ + 1) j])

/-- The primitive operation at position `i` of the sequence of slab `ℓ`, found by
division: with `blk` the length of the sequence of slab `ℓ - 1` plus 2, position
`i` lies in block number `i / blk`, whose level is the entry of the full schedule
with that number; offset `0` in the block is `pre`, the last offset is `post`, and
the offsets in between are the positions of the sequence of slab `ℓ - 1`. -/
def nthPrim (d : ℕ) : ℕ → ℕ → SlabPrim
  | 0, _ => .base
  | ℓ + 1, i =>
    if i % ((slabTrace d ℓ).length + 2) = 0 then
      .pre (ℓ + 1) ((fullSchedule d).getD (i / ((slabTrace d ℓ).length + 2)) 0)
    else if i % ((slabTrace d ℓ).length + 2) = (slabTrace d ℓ).length + 1 then
      .post (ℓ + 1) ((fullSchedule d).getD (i / ((slabTrace d ℓ).length + 2)) 0)
    else nthPrim d ℓ (i % ((slabTrace d ℓ).length + 2) - 1)

end CatalyticNC2


