-- Prove2me | Definitions.hex_d9.hex_f3.Def_CatalyticNC2_PrimSpec
-- name    : CatalyticNC2_PrimSpec
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T09:36:45.413252+00:00
-- url     : https://prove2.me/theorems/d9f34cd2-4607-5963-aa4b-2c6d14967bc9
-- title:
--   Contracts for register-program fragments of the catalytic algorithm
-- statement:
--   This file states two predicates used to specify the pieces of the register program that carries out the catalytic circuit-evaluation algorithm on the tape.
--
--   The register language is the one used by the platform's catalytic matching development, with $512$ registers holding numbers below $2^w$, a read-only input head, a head on the catalytic tape and an output.
--
--   1. **Standing conditions.** A state satisfies the standing conditions for an input $p\cdot\operatorname{enc}(I)$ of length $n$, slab depth $b$, slab count $L$, register width $w$ and constant $c$ when: all registers are below $2^w$; register $0$ holds $n+2$, register $1$ holds $b$, register $2$ holds $L$, register $3$ holds $|p|$; the input head is within the input; the catalytic head is within the first $S$ cells, where $S$ is the size of the layout; the catalytic tape has at least $S$ cells; and
--   $$c\,\bigl(\lfloor\log_2(n+2)\rfloor+1+b+L\lfloor\log_2(b+2)\rfloor\bigr)\le w .$$
--
--   2. **Implementing a primitive operation.** A program fragment taking state $s$ to state $s'$ implements a primitive operation $p$ of the abstract algorithm (a direct scan, or an addition before or after a source call) when the buffers and banks stored on the tape of $s'$ are those obtained by applying $p$ to the buffers and banks stored on the tape of $s$; every cell that is not used by the layout is unchanged; and the tape length, the output and the registers numbered below $64$ are unchanged.
--
--   The second predicate is how each piece of the program is tied to the abstract algorithm, whose correctness is proved separately.
--
--   **Formalization Note** The catalytic head is required to stay within the layout because the tape may be arbitrarily longer than the layout and the step bounds of the fragments do not depend on its length.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8, Section 4, paragraph "Resources and uniformity" (program-level bookkeeping of the formalization)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticNC2

open CatalyticMatching.Impl CatalyticMatching.General

/-- The standing conditions on a register-machine state during the simulation of
the instance `I` with slab depth `b` and `L` slabs, on the input `pre ++ I.encode`,
with registers of width `w`: all registers fit; register 0 holds the input length
plus 2, register 1 holds `b`, register 2 holds `L`, register 3 holds the length of
`pre`; the input head is in range; the catalytic head is within the layout; the
catalytic tape is long enough for the layout;
and the registers are wide enough (with constant `c`). -/
def CoreState (pre : List Bool) (I : Instance) (b L w c : ℕ) (s : St NR) : Prop :=
  RegOK w s ∧
  s.reg (rg 0) = (pre ++ I.encode).length + 2 ∧
  s.reg (rg 1) = b ∧ s.reg (rg 2) = L ∧ s.reg (rg 3) = pre.length ∧
  s.ih ≤ (pre ++ I.encode).length + 1 ∧
  s.ch ≤ (Layout.mk I.gates.length b L).size ∧
  (Layout.mk I.gates.length b L).size ≤ s.cat.length ∧
  c * (logBudget (pre ++ I.encode).length + b + L * Nat.log 2 (b + 2)) ≤ w

/-- What a program fragment must achieve to implement the primitive operation `p`
of the abstract algorithm (with cyclic orders `ord`) on the catalytic tape: the
buffers and banks stored on the new tape are those obtained by applying `p` to the
buffers and banks stored on the old tape; cells that hold no memory bit are
unchanged; the tape length, the output and the registers numbered below 64 are
unchanged. -/
def PrimPost (I : Instance) (b L : ℕ)
    (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
    (p : SlabPrim) (s s' : St NR) : Prop :=
  (memOf (Layout.mk I.gates.length b L) s'.cat).buf =
    (applyPrim (b + 1) (fun _ => algOp I.gates I.input b ord)
      (roundVec I.gates I.input 0, 0) p (memOf (Layout.mk I.gates.length b L) s.cat)).buf ∧
  (memOf (Layout.mk I.gates.length b L) s'.cat).bank =
    (applyPrim (b + 1) (fun _ => algOp I.gates I.input b ord)
      (roundVec I.gates I.input 0, 0) p (memOf (Layout.mk I.gates.length b L) s.cat)).bank ∧
  (∀ a, ¬ (Layout.mk I.gates.length b L).Used a → s'.cat.getD a false = s.cat.getD a false) ∧
  s'.cat.length = s.cat.length ∧ s'.out = s.out ∧
  (∀ q : Reg, q.val < 64 → s'.reg q = s.reg q)

end CatalyticNC2


