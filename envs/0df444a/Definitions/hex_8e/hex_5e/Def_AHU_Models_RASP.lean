-- Prove2me | Definitions.hex_8e.hex_5e.Def_AHU_Models_RASP
-- name    : AHU_Models_RASP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:52:58.83256+00:00
-- url     : https://prove2.me/theorems/8e5e74ae-299c-5f11-8af0-ddc47c13201c
-- title:
--   Random access stored program machines (Fig. 1.12) and their uniform and logarithmic costs
-- statement:
--   A **random access stored program machine** (RASP) is like a RAM except that its program is stored in the memory and may modify itself, and indirect addressing is not permitted. Each instruction occupies two consecutive registers: the first holds the operation code and the second the address. The codes are those of Fig. 1.12: 1 LOAD $i$, 2 LOAD $=i$, 3 STORE $i$, 4 ADD $i$, 5 ADD $=i$, 6 SUB $i$, 7 SUB $=i$, 8 MULT $i$, 9 MULT $=i$, 10 DIV $i$, 11 DIV $=i$, 12 READ $i$, 13 WRITE $i$, 14 WRITE $=i$, 15 JUMP $i$, 16 JGTZ $i$, 17 JZERO $i$, 18 HALT. The state is the memory map $c$ and the location counter, which indicates the first of the two registers of the current instruction. Initially the location counter is at a specified register, all but finitely many registers hold $0$, and the accumulator holds $0$. After each instruction the location counter increases by 2, except that JUMP $i$, JGTZ $i$ (accumulator positive) and JZERO $i$ (accumulator zero) set it to $i$. The effect of each instruction is that of the corresponding RAM instruction, and an invalid operation code halts the machine. Under the logarithmic cost the instruction stored in registers $j,j+1$ is charged, in addition, $l(j)$ for accessing it: ADD $=i$ costs $l(j)+l(c(0))+l(i)$ and ADD $i$ costs $l(j)+l(c(0))+l(i)+l(c(i))$. Time complexity is defined as for the RAM.
--
--   **Formalization Note** A RASP program is a finitely supported initial memory with accumulator $0$ together with a start register. Every instruction is charged $l(j)$ plus the logarithmic cost of the corresponding RAM instruction; an invalid one is charged as HALT. A negative register address or a negative jump target counts as invalid and halts the machine.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §1.4, pp. 15–16, 18 (Fig. 1.12)

import Mathlib
import Definitions.hex_29.hex_5c.Def_AHU_Models_RAM

/-!
The random access stored program machine (RASP) of Aho, Hopcroft & Ullman, *The Design and
Analysis of Computer Algorithms* (1974), §1.4, pp. 15–16.

The instruction set is that of the RAM without indirect addressing; the program is in the
registers of the memory, each instruction occupying two consecutive registers: the first holds
the operation code of Fig. 1.12 (p. 15), the second the address (`i`, or the literal `i` of
`=i`). The state is the memory map and the location counter, which indicates the first of the
two registers of the current instruction. Initially the location counter is at a specified
register, all but finitely many registers hold `0` and the accumulator holds `0`. After each
instruction the location counter is increased by 2, except for `JUMP i`, `JGTZ i` (accumulator
positive) and `JZERO i` (accumulator `0`), which set it to `i`; the effect of each instruction is
that of the corresponding RAM instruction (p. 16). An invalid operation code halts the machine
(p. 18), as does a negative register address or jump target. Under the logarithmic cost
criterion the instruction stored in registers `j, j + 1` is charged `l(j)` for accessing it plus
the cost of the corresponding RAM instruction (p. 16: `ADD =i` costs `l(j) + l(c(0)) + l(i)`,
`ADD i` costs `l(j) + l(c(0)) + l(i) + l(c(i))`).
-/

namespace AHU.Models

namespace RASP

/-- A RASP program (p. 15): the initial contents of the memory, all but finitely many registers
being `0` and the accumulator (register `0`) being `0`, and the register at which the location
counter starts. -/
structure Program where
  mem : ℕ →₀ ℤ
  start : ℕ
  acc_zero : mem 0 = 0

/-- The initial configuration on input tape `x`: the memory holds the program, the location
counter is at the specified register, the input head is on the first square and the output tape
is blank. -/
def init (P : Program) (x : List ℤ) : Config := ⟨P.mem, P.start, x, []⟩

/-- Decoding the instruction with operation code `op` and address `i` by the code of Fig. 1.12
(p. 15) into the corresponding RAM instruction (with a direct or literal operand): 1 `LOAD i`,
2 `LOAD =i`, 3 `STORE i`, 4 `ADD i`, 5 `ADD =i`, 6 `SUB i`, 7 `SUB =i`, 8 `MULT i`, 9 `MULT =i`,
10 `DIV i`, 11 `DIV =i`, 12 `READ i`, 13 `WRITE i`, 14 `WRITE =i`, 15 `JUMP i`, 16 `JGTZ i`,
17 `JZERO i`, 18 `HALT`. Any other code, and a negative register address or jump target, is
invalid (`none`). -/
def decode (op i : ℤ) : Option RAM.Instr :=
  let r : Option ℕ := if 0 ≤ i then some i.toNat else none
  if op = 1 then r.map fun n => .load (.reg n)
  else if op = 2 then some (.load (.lit i))
  else if op = 3 then r.map fun n => .store (.reg n)
  else if op = 4 then r.map fun n => .add (.reg n)
  else if op = 5 then some (.add (.lit i))
  else if op = 6 then r.map fun n => .sub (.reg n)
  else if op = 7 then some (.sub (.lit i))
  else if op = 8 then r.map fun n => .mult (.reg n)
  else if op = 9 then some (.mult (.lit i))
  else if op = 10 then r.map fun n => .div (.reg n)
  else if op = 11 then some (.div (.lit i))
  else if op = 12 then r.map fun n => .read (.reg n)
  else if op = 13 then r.map fun n => .write (.reg n)
  else if op = 14 then some (.write (.lit i))
  else if op = 15 then r.map fun n => .jump n
  else if op = 16 then r.map fun n => .jgtz n
  else if op = 17 then r.map fun n => .jzero n
  else if op = 18 then some .halt
  else none

/-- One step of the RASP (pp. 15–16): decode the instruction in registers `j = LC` and `j + 1`
and execute it as the corresponding RAM instruction, the next instruction in sequence being at
`j + 2`; an invalid instruction halts the machine. -/
def step (s : Config) : Option Config :=
  match decode (s.c s.lc) (s.c (s.lc + 1)) with
  | none => none
  | some ins => RAM.exec ins s (s.lc + 2)

/-- The cost of the instruction executed in configuration `s` under cost criterion `cc` (p. 16):
one unit under the uniform criterion; under the logarithmic criterion `l(LC)` for accessing the
instruction plus the logarithmic cost of the corresponding RAM instruction (Fig. 1.11), an
invalid instruction being charged as `HALT`. -/
def cost (cc : CostCriterion) (s : Config) : ℕ :=
  match cc with
  | .uniform => 1
  | .logarithmic =>
    logLen (s.lc : ℤ) +
      match decode (s.c s.lc) (s.c (s.lc + 1)) with
      | none => 1
      | some ins => RAM.instrLogCost ins s

/-- The time taken by the RASP program `P` on input tape `x` under cost criterion `cc` (`⊤` if it
does not halt). -/
noncomputable def runTime (cc : CostCriterion) (P : Program) (x : List ℤ) : ℕ∞ :=
  runCost step (cost cc) (init P x)

/-- The RASP program `P` maps input tape `x` to output tape `y`. -/
def Outputs (P : Program) (x y : List ℤ) : Prop :=
  AHU.Models.Outputs step (init P x) y

/-- The (worst-case) time complexity of the RASP program `P` under cost criterion `cc`, for the
input-size measure `size` (p. 16, defined as for the RAM, p. 12). -/
noncomputable def timeComplexity (cc : CostCriterion) (P : Program) (size : List ℤ → ℕ)
    (n : ℕ) : ℕ∞ :=
  worstCase (runTime cc P) size n

end RASP

end AHU.Models


