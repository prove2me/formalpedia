-- Prove2me | Definitions.hex_29.hex_5c.Def_AHU_Models_RAM
-- name    : AHU_Models_RAM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:25.107146+00:00
-- url     : https://prove2.me/theorems/295c0960-3d13-5809-8e83-cc70a6b94593
-- title:
--   Random access machines (Figs. 1.3–1.5), the uniform and logarithmic cost criteria (Figs. 1.10–1.11) and worst-case time complexity
-- statement:
--   A **random access machine** (RAM) has a read-only input tape of integers, a write-only output tape, registers $r_0,r_1,\dots$ each holding an integer of arbitrary size ($r_0$ is the accumulator), and a program: a finite sequence of instructions LOAD $a$, STORE $a$, ADD $a$, SUB $a$, MULT $a$, DIV $a$, READ $a$, WRITE $a$, JUMP $b$, JGTZ $b$, JZERO $b$, HALT (Fig. 1.4), where an operand $a$ is $=i$, $i$ or $*i$ with values $v(=i)=i$, $v(i)=c(i)$, $v(*i)=c(c(i))$, and $b$ is a label. Initially every register is $0$, the location counter is at the first instruction and the output tape is blank; Fig. 1.5 gives the meaning of each instruction ($c(0)\leftarrow\lfloor c(0)/v(a)\rfloor$ for DIV). Undefined instructions such as STORE $=i$ act as HALT; indirect addressing through a register holding j ≤ 0 and division by zero halt the machine. A RAM program defines a partial mapping from input tapes to output tapes.
--
--   Under the **uniform cost criterion** each instruction costs one unit. Under the **logarithmic cost criterion**, with $l(i)=\lfloor\log|i|\rfloor+1$ for $i\ne0$ and $l(0)=1$, an operand costs $t(=i)=l(i)$, $t(i)=l(i)+l(c(i))$, $t(*i)=l(i)+l(c(i))+l(c(c(i)))$ (Fig. 1.10), and the instructions cost LOAD $t(a)$; STORE $i$: $l(c(0))+l(i)$; STORE $*i$: $l(c(0))+l(i)+l(c(i))$; ADD/SUB/MULT/DIV $a$: $l(c(0))+t(a)$; READ $i$: $l(\text{input})+l(i)$; READ $*i$: $l(\text{input})+l(i)+l(c(i))$; WRITE $a$: $t(a)$; JUMP: 1; JGTZ, JZERO: $l(c(0))$; HALT: 1 (Fig. 1.11). The **time complexity** of a program is the function giving, for each $n$, the maximum over all inputs of size $n$ of the sum of the costs of the instructions executed.
--
--   **Formalization Note** A label is the index of the instruction it labels, and the location counter is that index. The input tape is a finite list of integers. Indirect addressing $*i$ halts when $j=c(i)\le 0$: the condition on p. 7 is printed with a faint glyph, read as "$j\le 0$" because the proof of Theorem 1.3 (p. 32) halts when the pointer register holds $0$. Besides the halting cases the book names, reading when no input square is left and a location counter outside the program also halt the machine. Each executed instruction, the halting one included, is charged its Fig. 1.11 cost when that is defined and $1$ (the cost of HALT) otherwise. Runs are given for an arbitrary deterministic step function on the shared configuration type (memory map, location counter, unread input, output), which the RASP reuses. The run time is in $\mathbb N_\infty$ ($\top$ for a run that does not halt), and the time complexity is a supremum in $\mathbb N_\infty$ over the inputs of size $n$ for an arbitrary size measure.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §§1.2–1.3, pp. 5–13 (Figs. 1.3–1.5, 1.10, 1.11)

import Mathlib

/-!
The random access machine (RAM) of Aho, Hopcroft & Ullman, *The Design and Analysis of Computer
Algorithms* (1974), §§1.2–1.3, pp. 5–13: an accumulator machine with a read-only input tape of
integers, a write-only output tape of integers, registers `r₀, r₁, …` holding integers of
arbitrary size (`r₀` is the accumulator), and a program that is a finite sequence of the
instructions of Fig. 1.4 (p. 6) with the meaning of Fig. 1.5 (p. 8). Costs follow the uniform
cost criterion and the logarithmic cost criterion of §1.3 (`l(i)`, Figs. 1.10–1.11, pp. 12–13);
time complexity is the worst case over all inputs of size `n` (p. 12).

The run machinery (`traceFrom`, `HaltsAt`, `runCost`, `Outputs`, `worstCase`) is stated for an
arbitrary deterministic step function on `Config`, so that the stored-program machine (RASP,
§1.4) shares it.

Conventions (encodings of the book's informal description):
* a label `b` is the index (from `0`) of the instruction it labels; the location counter is that
  index;
* the input tape is a finite list of integers, of which `Config.input` is the unread part;
* the following halt the machine, as the book's "may be considered equivalent to HALT" (p. 7):
  `HALT`; a location counter outside the program; the undefined instructions `STORE =i` and
  `READ =i`; indirect addressing `*i` with `j = c(i) ≤ 0` (p. 7, "If j ≤ 0, then the machine
  halts"; the faint glyph is read as `≤` because the proof of Theorem 1.3, p. 32, halts when the
  pointer register holds `0`); division by zero (p. 7); reading when no input square is left;
* each executed instruction, including the one at which the machine halts, is charged its cost
  of Fig. 1.11 when that cost is defined, and `1` (the cost of `HALT`) otherwise.
-/

namespace AHU.Models

/-- The logarithmic function on the integers (p. 12): `l(i) = ⌊log |i|⌋ + 1` for `i ≠ 0`
(logarithm base 2, footnote p. 3), and `l(0) = 1`. -/
def logLen (i : ℤ) : ℕ :=
  if i = 0 then 1 else Nat.log 2 i.natAbs + 1

/-- The two cost criteria of §1.3 (p. 12). -/
inductive CostCriterion
  | uniform
  | logarithmic
  deriving DecidableEq

/-- The state of a RAM (p. 7), also used for the RASP (p. 15): the memory map `c` (`c i` is the
contents of register `i`, `c 0` is the accumulator), the location counter, the part of the input
tape not yet read, and the integers printed on the output tape so far, in the order printed. -/
structure Config where
  c : ℕ → ℤ
  lc : ℕ
  input : List ℤ
  out : List ℤ

/-! ### Runs of a deterministic machine -/

/-- The configuration after `t` steps of `step` from `s₀` (`none` once the machine has halted:
`step s = none` means that the machine halts when it is in configuration `s`). -/
def traceFrom (step : Config → Option Config) (s₀ : Config) : ℕ → Option Config
  | 0 => some s₀
  | t + 1 => (traceFrom step s₀ t).bind step

/-- Started in `s₀`, the machine executes instructions in configurations
`traceFrom step s₀ 0, …, traceFrom step s₀ t` and halts at the `(t+1)`-st, in configuration
`s`. -/
def HaltsAt (step : Config → Option Config) (s₀ : Config) (t : ℕ) (s : Config) : Prop :=
  traceFrom step s₀ t = some s ∧ step s = none

/-- The sum of the costs of the first `t + 1` instructions executed from `s₀`. -/
def totalCost (step : Config → Option Config) (cost : Config → ℕ) (s₀ : Config) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (t + 1), ((traceFrom step s₀ u).map cost).getD 0

/-- The time of the computation from `s₀`: the sum of the costs of all instructions executed,
the halting one included, if the machine halts, and `⊤` if it does not halt. -/
noncomputable def runCost (step : Config → Option Config) (cost : Config → ℕ) (s₀ : Config) :
    ℕ∞ := by
  classical
  exact if h : ∃ t s, HaltsAt step s₀ t s then (totalCost step cost s₀ (Nat.find h) : ℕ∞) else ⊤

/-- Started in `s₀`, the machine halts with `y` written on its output tape. -/
def Outputs (step : Config → Option Config) (s₀ : Config) (y : List ℤ) : Prop :=
  ∃ t s, HaltsAt step s₀ t s ∧ s.out = y

/-- The worst-case value of `f` over all inputs of size `n` for the input-size measure `size`
(p. 12): `⨆_{size x = n} f x` in `ℕ∞` (`⊤` if some such computation does not halt or the times
are unbounded; `0` if no input has size `n`). -/
noncomputable def worstCase (f : List ℤ → ℕ∞) (size : List ℤ → ℕ) (n : ℕ) : ℕ∞ :=
  ⨆ (x : List ℤ) (_ : size x = n), f x

namespace RAM

/-- An operand (p. 7): `=i` (the integer `i` itself), `i` (the contents of register `i`, `i ≥ 0`)
or `*i` (indirect addressing: the contents of register `c(i)`). -/
inductive Operand
  | lit (i : ℤ)
  | reg (i : ℕ)
  | ind (i : ℕ)

/-- The RAM instructions of Fig. 1.4 (p. 6). A label `b` is the index of the instruction it
labels. `STORE` and `READ` take an operand of the form `i` or `*i`; `STORE =i` and `READ =i` are
undefined and act as `HALT` (p. 7). -/
inductive Instr
  | load (a : Operand)
  | store (a : Operand)
  | add (a : Operand)
  | sub (a : Operand)
  | mult (a : Operand)
  | div (a : Operand)
  | read (a : Operand)
  | write (a : Operand)
  | jump (b : ℕ)
  | jgtz (b : ℕ)
  | jzero (b : ℕ)
  | halt

/-- A RAM program: a finite sequence of instructions (p. 6). -/
abbrev Program := List Instr

/-- The initial state on input tape `x` (p. 7): every register holds `0`, the location counter
is at the first instruction, the input head is on the first square of `x` and the output tape is
blank. -/
def init (x : List ℤ) : Config := ⟨fun _ => 0, 0, x, []⟩

/-- The value `v(a)` of an operand (p. 7): `v(=i) = i`, `v(i) = c(i)`, `v(*i) = c(c(i))`;
`none` when `c(i) ≤ 0` in indirect addressing (the machine halts). -/
def value (c : ℕ → ℤ) : Operand → Option ℤ
  | .lit i => some i
  | .reg i => some (c i)
  | .ind i => if c i ≤ 0 then none else some (c (c i).toNat)

/-- The register written by `STORE a` / `READ a` (Fig. 1.5): register `i` for `i`, register
`c(i)` for `*i`; `none` for `=i` (undefined instruction) and for `c(i) ≤ 0`. -/
def target (c : ℕ → ℤ) : Operand → Option ℕ
  | .lit _ => none
  | .reg i => some i
  | .ind i => if c i ≤ 0 then none else some (c i).toNat

/-- The effect of instruction `ins` in configuration `s` (Fig. 1.5, p. 8), where `next` is the
location of the next instruction in sequence; `none` means the machine halts. `DIV` stores the
floor `⌊c(0)/v(a)⌋` (`Int.fdiv`). -/
def exec (ins : Instr) (s : Config) (next : ℕ) : Option Config :=
  match ins with
  | .load a => (value s.c a).map fun v => { s with c := Function.update s.c 0 v, lc := next }
  | .store a =>
      (target s.c a).map fun j => { s with c := Function.update s.c j (s.c 0), lc := next }
  | .add a =>
      (value s.c a).map fun v => { s with c := Function.update s.c 0 (s.c 0 + v), lc := next }
  | .sub a =>
      (value s.c a).map fun v => { s with c := Function.update s.c 0 (s.c 0 - v), lc := next }
  | .mult a =>
      (value s.c a).map fun v => { s with c := Function.update s.c 0 (s.c 0 * v), lc := next }
  | .div a =>
      (value s.c a).bind fun v =>
        if v = 0 then none
        else some { s with c := Function.update s.c 0 (Int.fdiv (s.c 0) v), lc := next }
  | .read a =>
      (target s.c a).bind fun j =>
        match s.input with
        | [] => none
        | sym :: rest => some { s with c := Function.update s.c j sym, input := rest, lc := next }
  | .write a => (value s.c a).map fun v => { s with out := s.out ++ [v], lc := next }
  | .jump b => some { s with lc := b }
  | .jgtz b => some { s with lc := if 0 < s.c 0 then b else next }
  | .jzero b => some { s with lc := if s.c 0 = 0 then b else next }
  | .halt => none

/-- One step of program `P`: execute the instruction at the location counter; a location counter
outside the program halts the machine. -/
def step (P : Program) (s : Config) : Option Config :=
  match P[s.lc]? with
  | none => none
  | some ins => exec ins s (s.lc + 1)

/-- The logarithmic cost `t(a)` of an operand (Fig. 1.10, p. 12): `l(i)` for `=i`,
`l(i) + l(c(i))` for `i`, `l(i) + l(c(i)) + l(c(c(i)))` for `*i`. -/
def operandCost (c : ℕ → ℤ) : Operand → ℕ
  | .lit i => logLen i
  | .reg i => logLen i + logLen (c i)
  | .ind i => logLen i + logLen (c i) + logLen (c (c i).toNat)

/-- The address part of the logarithmic cost of `STORE a` and `READ a` (Fig. 1.11, p. 13):
`l(i)` for `i`, `l(i) + l(c(i))` for `*i`. -/
def addrCost (c : ℕ → ℤ) : Operand → ℕ
  | .lit i => logLen i
  | .reg i => logLen i
  | .ind i => logLen i + logLen (c i)

/-- The logarithmic cost of executing `ins` in configuration `s` (Fig. 1.11, p. 13), with
`l(input)` the length of the integer read; `1` (the cost of `HALT`) when the instruction is
undefined there and so halts the machine (`STORE =i`, `READ =i`, `*i` with `c(i) ≤ 0`, `READ`
with no input left). Division by zero is charged its Fig. 1.11 cost. -/
def instrLogCost (ins : Instr) (s : Config) : ℕ :=
  match ins with
  | .load a => if (value s.c a).isSome then operandCost s.c a else 1
  | .store a => if (target s.c a).isSome then logLen (s.c 0) + addrCost s.c a else 1
  | .add a => if (value s.c a).isSome then logLen (s.c 0) + operandCost s.c a else 1
  | .sub a => if (value s.c a).isSome then logLen (s.c 0) + operandCost s.c a else 1
  | .mult a => if (value s.c a).isSome then logLen (s.c 0) + operandCost s.c a else 1
  | .div a => if (value s.c a).isSome then logLen (s.c 0) + operandCost s.c a else 1
  | .read a =>
      match target s.c a, s.input with
      | some _, sym :: _ => logLen sym + addrCost s.c a
      | _, _ => 1
  | .write a => if (value s.c a).isSome then operandCost s.c a else 1
  | .jump _ => 1
  | .jgtz _ => logLen (s.c 0)
  | .jzero _ => logLen (s.c 0)
  | .halt => 1

/-- The cost of the instruction executed by `P` in configuration `s` under cost criterion `cc`:
one unit under the uniform cost criterion (p. 12), `instrLogCost` under the logarithmic one; a
location counter outside the program is charged as `HALT`. -/
def cost (cc : CostCriterion) (P : Program) (s : Config) : ℕ :=
  match cc with
  | .uniform => 1
  | .logarithmic =>
    match P[s.lc]? with
    | none => 1
    | some ins => instrLogCost ins s

/-- The time taken by `P` on input tape `x` under cost criterion `cc`: the sum of the costs of
the instructions executed, `⊤` if `P` does not halt on `x`. -/
noncomputable def runTime (cc : CostCriterion) (P : Program) (x : List ℤ) : ℕ∞ :=
  runCost (step P) (cost cc P) (init x)

/-- `P` maps input tape `x` to output tape `y`: started on `x`, `P` halts with exactly the
integers `y` printed on its output tape (p. 7: a RAM program defines a partial mapping from input
tapes to output tapes). -/
def Outputs (P : Program) (x y : List ℤ) : Prop :=
  AHU.Models.Outputs (step P) (init x) y

/-- The (worst-case) time complexity of `P` under cost criterion `cc` (p. 12) for the input-size
measure `size`: the maximum over all inputs `x` of size `n` of the sum of the costs of the
instructions executed (`⊤` where it is undefined because `P` does not halt). -/
noncomputable def timeComplexity (cc : CostCriterion) (P : Program) (size : List ℤ → ℕ)
    (n : ℕ) : ℕ∞ :=
  worstCase (runTime cc P) size n

end RAM

end AHU.Models


