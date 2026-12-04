-- Prove2me | Definitions.hex_6c.hex_10.Def_BlottoFPTAS_Main_BitRAMAddrSpace
-- name    : BlottoFPTAS_Main_BitRAMAddrSpace
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-04T05:07:25.861481+00:00
-- url     : https://prove2.me/theorems/6c101b89-f829-5ed8-be3e-acac53348c3a
-- title:
--   Working bits of the finite-bit rational RAM with memory addresses charged
-- statement:
--   The **working bits with addresses charged** of the finite-bit rational RAM count, for a machine state, the encoding sizes of all nonzero registers, plus, for every nonzero memory cell, the encoding size of its address and of its content, plus the length of the output written so far:
--   $$\mathrm{spaceAddr}(s)=\sum_{r}\mathrm{size}(\mathrm{reg}_r)+\sum_{a:\,M[a]\neq0}\big(\mathrm{size}(a)+\mathrm{size}(M[a])\big)+|\mathrm{out}| .$$
--   The working bits of a halting run, $\mathrm{workingBitsAddr}$, are the maximum of this quantity over the states of the run. Here $\mathrm{size}(p/q)$ is the number of binary digits of $|p|$ and of $q$ plus one sign bit.
--
--   This is the measure of "working bits" used for the finite-bit bounds of Theorem 5.1 and Lemma 5.6. A count of working bits has to bound the number of distinguishable machine states, and the address of an occupied cell is part of the state.
--
--   **Formalization Note** The earlier measure `BitRAM.space` charges only the contents of the cells. Since the memory is indexed by all integers, a program could then store information in the choice of the occupied addresses: $k$ cells holding the value $1$ at addresses of $2k$ bits realize $2^{k^2}$ different memories, all charged $3k$ bits. This was observed by Yu-Fang Chen, Kai-Min Chung, Shih-Han Hung and Yi Lee. Registers are named by the finitely many indices in the program text and are charged as before. One has $\mathrm{space}(s)\le\mathrm{spaceAddr}(s)$ for every state, so a bound on the new measure implies the same bound on the old one; a program that keeps its data in consecutive cells $0,\dots,N-1$ pays at most $\log_2N+2$ extra bits per cell.
-- source:
--   Bichler, Ghosh, Efficient Equilibrium Computation in Colonel Blotto Games, arXiv:2611.05221 (held version, sha256 cac3638e…), Theorem 5.1, pp. 27–28; Lemma 5.6, p. 35; Appendix F, pp. 62–63

import Mathlib
import Definitions.hex_fe.hex_fe.Def_BlottoFPTAS_Main_Sizes
import Definitions.hex_d4.hex_f2.Def_BlottoFPTAS_Main_BitRAM

namespace BlottoFPTAS.Main

/-!
# Working bits of the finite-bit model, with memory addresses charged

Bichler, Ghosh, *Efficient Equilibrium Computation in Colonel Blotto Games*, arXiv:2611.05221
(held version sha256 cac3638e…): Theorem 5.1, pp. 27–28 ("working bits"); Lemma 5.6, p. 35;
Appendix F, pp. 62–63 (table of working bits per stage and the release schedule).

**Formalization Note.**
* `BitRAM.space` (definition `BlottoFPTAS_Main_BitRAM`) adds the sizes of the rationals stored in
  the nonzero registers and memory cells and the length of the output. It does not charge *where*
  a memory cell is. The memory is indexed by all integers, so a program can store information in
  the choice of the addresses it occupies: `k` cells holding the value `1` at addresses of `2k`
  bits each realize `2^{k²}` different memories that are all charged `3k` bits (observation of
  Yu-Fang Chen, Kai-Min Chung, Shih-Han Hung and Yi Lee). A count of working bits must bound the
  number of distinguishable states, so that measure is too small.
* `BitRAM.spaceAddr` charges, for every nonzero memory cell, the size of its address in addition
  to the size of its content. Registers are named by the finitely many indices that occur in the
  program text, so they carry no such information and are charged as before.
  `BitRAM.workingBitsAddr` is the maximum of `spaceAddr` over the states of a halting run.
* `space s ≤ spaceAddr s` for every state, so a bound on `workingBitsAddr` implies the same bound
  on `workingBits`. A program that keeps its data in consecutive cells `0, …, N − 1` pays at most
  `log₂ N + 2` extra bits per cell, which the polylogarithmic factors of the paper's `Õ` bounds
  absorb.
-/

namespace BitRAM

/-- The working bits of a state with addresses charged: sizes of all nonzero registers; for every
nonzero memory cell, the size of its address plus the size of its content; and the output written
so far. -/
noncomputable def spaceAddr (s : State) : ℕ :=
  (s.regs.sum fun _ q => ratSize q) + (s.mem.sum fun a q => ratSize (a : ℚ) + ratSize q) +
    s.out.length

/-- Working bits of a halting run with addresses charged: the maximum of `spaceAddr` over its
states. -/
noncomputable def workingBitsAddr (P : Program) (inp : List Bool) (ω : ℕ → Bool) : ℕ :=
  (Finset.range (haltStep P inp ω + 1)).sup fun k => spaceAddr (run P inp ω k)

end BitRAM

end BlottoFPTAS.Main


