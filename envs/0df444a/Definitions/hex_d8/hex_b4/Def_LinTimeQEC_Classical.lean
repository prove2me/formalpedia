-- Prove2me | Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
-- name    : LinTimeQEC_Classical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:00.821942+00:00
-- url     : https://prove2.me/theorems/d8b4e122-3227-530a-b488-b109d9ed7087
-- title:
--   Classical cost model: Boolean circuits of fan-in two and a unit-cost RAM
-- statement:
--   The paper measures "the time, also called the complexity, of an algorithm" by "the total number of gates" (p. 1). Two models are used.
--
--   1. **Parallel** claims (constant/logarithmic depth): **Boolean circuits of fan-in at most two**: inputs are wires $0,\dots,n_{in}-1$, gate $k$ (a constant or an arbitrary Boolean function of two earlier wires) is wire $n_{in}+k$, outputs are listed wires. **Size** = number of gates; **depth** = longest input-to-output path.
--   2. **Sequential** claims ("linear time", "a linear number of classical gates" of the sequential algorithms): a **unit-cost RAM** with registers $R[0],R[1],\dots\in\mathbb N$ and instructions $R[r]:=c$, $R[r]:=R[a]+R[b]$, $R[r]:=R[a]\dot- R[b]$, $R[r]:=R[R[a]]$, $R[R[a]]:=R[r]$, jump-if-zero and halt. On input bits $x$, $R[0]=|x|$ and $R[i+1]=x_i$; on halting the output is $R[1]\ne0,\dots,R[R[0]]\ne0$. A **RAM procedure** is a program with a time budget; it fails if it does not halt within the budget; its **cost** is program length plus budget.
--
--   A **classical model** is a type of programs with a partial input-output semantics on bit strings; the two models are instances.
--
--   **Formalization Note** Algorithms are syntactic objects with a cost, never arbitrary functions. Counting the program length in the RAM cost rules out per-instance lookup tables (decision trees), so a linear RAM cost is a genuine linear-time bound.
-- source:
--   arXiv:2603.04543v2, Section 1, p. 1; Sections 4.3, 5.2-5.3, pp. 17-20, 24, 28, 31

import Mathlib

set_option autoImplicit false

/-!
The classical cost model of Wills, Lin, Zhang, Hsieh, *Linear-Time Encodable and Decodable
Quantum Error-Correcting Codes*, arXiv:2603.04543v2 (p. 1: "the time, also called the
complexity, of an algorithm refers to the total number of gates"; pp. 17–20, 24, 28, 31).

* Parallel claims (constant or logarithmic depth): Boolean circuits of fan-in at most two;
  size = number of gates, depth = longest input-to-output path.
* Sequential claims ("linear time", "a linear number of classical gates" for the sequential
  algorithms): a unit-cost random-access machine (RAM) with addition, truncated subtraction,
  indirect addressing and a conditional jump. A program comes with a time budget; its cost is
  its length plus its budget.
-/

namespace LinTimeQEC

/-! ### Boolean circuits of fan-in at most two -/

/-- A non-input gate: a constant, or an arbitrary Boolean function of two earlier wires
(a fan-in-one gate reads the same wire twice). -/
inductive BGate where
  | const (b : Bool) : BGate
  | op (f : Bool → Bool → Bool) (a b : ℕ) : BGate

/-- A gate placed at wire `w` reads only earlier wires. -/
def BGate.WF (w : ℕ) : BGate → Prop
  | .const _ => True
  | .op _ a b => a < w ∧ b < w

/-- A Boolean circuit of fan-in at most two: wires `0, …, nIn − 1` are the inputs, wire
`nIn + k` is gate `k`, and `outs` lists the output wires in order. -/
structure BoolCircuit where
  /-- Number of input wires. -/
  nIn : ℕ
  /-- The gates, in topological order. -/
  gates : List BGate
  /-- The output wires. -/
  outs : List ℕ
  /-- Gate `k` reads only wires `< nIn + k`. -/
  wf : ∀ (k : ℕ) (hk : k < gates.length), (gates[k]).WF (nIn + k)
  /-- Output wires exist. -/
  outs_lt : ∀ o ∈ outs, o < nIn + gates.length

/-- Value of a gate given the values of all earlier wires. -/
def BGate.val (vals : List Bool) : BGate → Bool
  | .const b => b
  | .op f a b => f (vals.getD a false) (vals.getD b false)

/-- Depth of a gate given the depths of the earlier wires. -/
def BGate.depth (ds : List ℕ) : BGate → ℕ
  | .const _ => 0
  | .op _ a b => 1 + max (ds.getD a 0) (ds.getD b 0)

/-- Values of all wires on input `x` (input wire `i` reads `x[i]`, missing bits are `false`). -/
def BoolCircuit.values (C : BoolCircuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun vals g => vals ++ [g.val vals]) (List.ofFn fun i : Fin C.nIn => x.getD i false)

/-- The output of a circuit on input `x`. -/
def BoolCircuit.eval (C : BoolCircuit) (x : List Bool) : List Bool :=
  C.outs.map fun o => (C.values x).getD o false

/-- Size: the number of gates. -/
def BoolCircuit.size (C : BoolCircuit) : ℕ := C.gates.length

/-- Depth of every wire (inputs have depth `0`). -/
def BoolCircuit.wireDepths (C : BoolCircuit) : List ℕ :=
  C.gates.foldl (fun ds g => ds ++ [g.depth ds]) (List.replicate C.nIn 0)

/-- Depth: the longest path from an input to an output wire. -/
def BoolCircuit.depth (C : BoolCircuit) : ℕ :=
  (C.outs.map fun o => C.wireDepths.getD o 0).foldr max 0

/-! ### Unit-cost random-access machine -/

/-- RAM instructions over registers `R[0], R[1], …` holding natural numbers. -/
inductive RAMInstr where
  /-- `R[r] := c` -/
  | const (r c : ℕ) : RAMInstr
  /-- `R[r] := R[a] + R[b]` -/
  | add (r a b : ℕ) : RAMInstr
  /-- `R[r] := R[a] - R[b]` (truncated) -/
  | sub (r a b : ℕ) : RAMInstr
  /-- `R[r] := R[R[a]]` (indirect load) -/
  | load (r a : ℕ) : RAMInstr
  /-- `R[R[a]] := R[r]` (indirect store) -/
  | store (a r : ℕ) : RAMInstr
  /-- if `R[r] = 0` jump to instruction `l` -/
  | jz (r l : ℕ) : RAMInstr
  /-- stop -/
  | halt : RAMInstr

/-- A RAM configuration: program counter and registers. -/
structure RAMState where
  /-- Program counter. -/
  pc : ℕ
  /-- Register contents. -/
  reg : ℕ → ℕ

/-- One step of a RAM program; `none` when the machine has halted (a `halt` instruction or a
program counter past the end). Each step costs one time unit. -/
def ramStep (prog : List RAMInstr) (s : RAMState) : Option RAMState :=
  match prog[s.pc]? with
  | none => none
  | some .halt => none
  | some (.const r c) => some ⟨s.pc + 1, Function.update s.reg r c⟩
  | some (.add r a b) => some ⟨s.pc + 1, Function.update s.reg r (s.reg a + s.reg b)⟩
  | some (.sub r a b) => some ⟨s.pc + 1, Function.update s.reg r (s.reg a - s.reg b)⟩
  | some (.load r a) => some ⟨s.pc + 1, Function.update s.reg r (s.reg (s.reg a))⟩
  | some (.store a r) => some ⟨s.pc + 1, Function.update s.reg (s.reg a) (s.reg r)⟩
  | some (.jz r l) => some ⟨if s.reg r = 0 then l else s.pc + 1, s.reg⟩

/-- Run for at most `fuel` steps; `some s` if the machine halts in state `s` within the budget,
`none` otherwise. -/
def ramRun (prog : List RAMInstr) : ℕ → RAMState → Option RAMState
  | 0, s => match ramStep prog s with
    | none => some s
    | some _ => none
  | fuel + 1, s => match ramStep prog s with
    | none => some s
    | some s' => ramRun prog fuel s'

/-- Initial configuration on input bits `x`: `R[0] = |x|`, `R[i+1] = x_i`, all other
registers `0`. -/
def ramInit (x : List Bool) : RAMState :=
  ⟨0, fun i => if i = 0 then x.length else if x.getD (i - 1) false then 1 else 0⟩

/-- Output convention: `R[0]` is the output length `ℓ` and the output bits are
`R[1] ≠ 0, …, R[ℓ] ≠ 0`. -/
def ramOutput (s : RAMState) : List Bool :=
  (List.range (s.reg 0)).map fun i => s.reg (i + 1) ≠ 0

/-- A RAM procedure: a program with a declared time budget. -/
structure RAMProc where
  /-- The program. -/
  prog : List RAMInstr
  /-- The time budget (number of steps). -/
  time : ℕ

/-- Output of a RAM procedure on input `x`: defined only if it halts within its budget. -/
def RAMProc.eval (P : RAMProc) (x : List Bool) : Option (List Bool) :=
  (ramRun P.prog P.time (ramInit x)).map ramOutput

/-- Sequential cost of a RAM procedure: program length plus time budget. -/
def RAMProc.cost (P : RAMProc) : ℕ := P.prog.length + P.time

/-! ### Classical models -/

/-- A classical computation model: syntactic programs with a (partial) input–output
semantics on bit strings. -/
structure ClassicalModel where
  /-- Programs. -/
  Prog : Type
  /-- Semantics: `none` means the program fails (e.g. exceeds its time budget). -/
  eval : Prog → List Bool → Option (List Bool)

/-- Boolean circuits of fan-in at most two (the parallel model). -/
def BoolModel : ClassicalModel := ⟨BoolCircuit, fun C x => some (C.eval x)⟩

/-- The unit-cost RAM with time budgets (the sequential model). -/
def RAMModel : ClassicalModel := ⟨RAMProc, RAMProc.eval⟩

/-! ### Token encodings (for explicitness statements) -/

/-- Tokens of a RAM instruction. -/
def RAMInstr.tokens : RAMInstr → List ℕ
  | .const r c => [0, r, c]
  | .add r a b => [1, r, a, b]
  | .sub r a b => [2, r, a, b]
  | .load r a => [3, r, a]
  | .store a r => [4, a, r]
  | .jz r l => [5, r, l]
  | .halt => [6]

/-- Tokens of a RAM procedure: program length, budget, instructions. -/
def RAMProc.tokens (P : RAMProc) : List ℕ :=
  [P.prog.length, P.time] ++ P.prog.flatMap RAMInstr.tokens

end LinTimeQEC


