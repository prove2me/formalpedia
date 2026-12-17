-- Prove2me | Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
-- name    : IdentifyControl_RealRAM
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:45:45.4803+00:00
-- url     : https://prove2.me/theorems/8ed5052a-6dbc-51bf-a7af-cc776903a131
-- title:
--   A deterministic unit-cost real RAM with an oracle
-- statement:
--   The algorithm model for inputs with real data (Corollaries 3.3, 4.2, 5.2, 5.4, Theorem 6.1). A program is a finite list of instructions acting on real cells $R[\cdot]$ and index cells $N[\cdot]$: integer real constants; $+,-,\times,/$ on reals; loads and stores through index cells; index constants, addition and truncated subtraction; branches on $R[i]<R[j]$ and $N[i]<N[j]$; an oracle instruction that answers a query (a list of indices read from consecutive index cells) with a real; and halt. Every instruction, an oracle call included, costs one step. The input is placed in the first index and real cells; the output set $S\subseteq\{0,\dots,m-1\}$ is $\{i: N[i]\neq0\}$ after the run.
--
--   **Formalization Note** There is no floor, real-to-index conversion or index multiplication, and real constants are integers, so a polynomial number of steps cannot do exponential work on packed numbers.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, algorithm statements of Corollaries 3.3, 4.2, 5.2, 5.4 and Theorem 6.1, pp. 8–17 (PDF 9–18)

import Mathlib

set_option autoImplicit false

namespace IdentifyControl

/-!
# A deterministic real RAM with an oracle

The algorithm model for the statements with real-valued inputs (arXiv:2602.16311v1,
Corollaries 3.3, 4.2, 5.2, 5.4 and Theorem 6.1): real weights `w ∈ ℝ^E`, a real affine basis,
a value oracle or an independence oracle. Such inputs have no finite binary code, so these
statements use the standard unit-cost real RAM: a machine with real cells and index cells,
exact field operations and comparisons on reals, addition, truncated subtraction and comparison on
indices, indirect addressing through index cells, and one oracle instruction. Every executed
instruction costs one step, an oracle call included ("oracle-polynomial time").

**Formalization Note** There is no floor, no real-to-index conversion and no index
multiplication, and real constants are integers: each of these would let a polynomial number of
steps do exponential work on packed numbers. Lean's `x / 0 = 0` is harmless (a program can test
for `0` first). A program counter past the end of the program acts as `halt`.
-/

/-- An instruction. `R[·]` are the real cells and `N[·]` the index cells.
* `rconst i c`: `R[i] := c` (an integer constant).
* `radd/rsub/rmul/rdiv i j k`: `R[i] := R[j] ∘ R[k]`.
* `rload i j`: `R[i] := R[N[j]]`; `rstore i j`: `R[N[i]] := R[j]`.
* `nconst i m`: `N[i] := m`; `nadd/nsub i j k`: `N[i] := N[j] + N[k]`, `N[j] ∸ N[k]`.
* `nload i j`: `N[i] := N[N[j]]`; `nstore i j`: `N[N[i]] := N[j]`.
* `rblt i j l`: if `R[i] < R[j]` go to `l`; `nblt i j l`: if `N[i] < N[j]` go to `l`.
* `oracle i j k`: `R[i] :=` the oracle's answer to the query `(N[N[j]], N[N[j]+1], …,
  N[N[j]+N[k]−1])`.
* `halt`. -/
inductive Instr where
  | rconst (i : ℕ) (c : ℤ)
  | radd (i j k : ℕ)
  | rsub (i j k : ℕ)
  | rmul (i j k : ℕ)
  | rdiv (i j k : ℕ)
  | rload (i j : ℕ)
  | rstore (i j : ℕ)
  | nconst (i m : ℕ)
  | nadd (i j k : ℕ)
  | nsub (i j k : ℕ)
  | nload (i j : ℕ)
  | nstore (i j : ℕ)
  | rblt (i j l : ℕ)
  | nblt (i j l : ℕ)
  | oracle (i j k : ℕ)
  | halt

/-- A program: a finite list of instructions. -/
abbrev Program := List Instr

/-- An oracle: an answer for every query, a finite list of indices. -/
abbrev Oracle := List ℕ → ℝ

/-- A machine state: program counter, real cells and index cells. -/
structure RAMState where
  pc : ℕ
  R : ℕ → ℝ
  N : ℕ → ℕ

/-- The initial state on the index input `nIn` and the real input `rIn`: `N[i] = nIn[i]`,
`R[i] = rIn[i]`, every other cell `0`, program counter `0`. -/
noncomputable def initState (nIn : List ℕ) (rIn : List ℝ) : RAMState :=
  ⟨0, fun i => rIn.getD i 0, fun i => nIn.getD i 0⟩

/-- The state is halted under `P`: its instruction is `halt` or the counter is past the end. -/
def IsHalted (P : Program) (s : RAMState) : Prop :=
  P[s.pc]? = none ∨ P[s.pc]? = some Instr.halt

/-- One step of `P` with oracle `O`; a halted state is unchanged. -/
noncomputable def step (P : Program) (O : Oracle) (s : RAMState) : RAMState :=
  match P[s.pc]? with
  | none => s
  | some Instr.halt => s
  | some (Instr.rconst i c) => ⟨s.pc + 1, Function.update s.R i (c : ℝ), s.N⟩
  | some (Instr.radd i j k) => ⟨s.pc + 1, Function.update s.R i (s.R j + s.R k), s.N⟩
  | some (Instr.rsub i j k) => ⟨s.pc + 1, Function.update s.R i (s.R j - s.R k), s.N⟩
  | some (Instr.rmul i j k) => ⟨s.pc + 1, Function.update s.R i (s.R j * s.R k), s.N⟩
  | some (Instr.rdiv i j k) => ⟨s.pc + 1, Function.update s.R i (s.R j / s.R k), s.N⟩
  | some (Instr.rload i j) => ⟨s.pc + 1, Function.update s.R i (s.R (s.N j)), s.N⟩
  | some (Instr.rstore i j) => ⟨s.pc + 1, Function.update s.R (s.N i) (s.R j), s.N⟩
  | some (Instr.nconst i m) => ⟨s.pc + 1, s.R, Function.update s.N i m⟩
  | some (Instr.nadd i j k) => ⟨s.pc + 1, s.R, Function.update s.N i (s.N j + s.N k)⟩
  | some (Instr.nsub i j k) => ⟨s.pc + 1, s.R, Function.update s.N i (s.N j - s.N k)⟩
  | some (Instr.nload i j) => ⟨s.pc + 1, s.R, Function.update s.N i (s.N (s.N j))⟩
  | some (Instr.nstore i j) => ⟨s.pc + 1, s.R, Function.update s.N (s.N i) (s.N j)⟩
  | some (Instr.rblt i j l) => if s.R i < s.R j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩
  | some (Instr.nblt i j l) => if s.N i < s.N j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩
  | some (Instr.oracle i j k) =>
      ⟨s.pc + 1,
        Function.update s.R i (O (List.ofFn fun t : Fin (s.N k) => s.N (s.N j + t))), s.N⟩

/-- The state after `T` steps of `P` with oracle `O` on input `(nIn, rIn)`. -/
noncomputable def stateAt (P : Program) (O : Oracle) (nIn : List ℕ) (rIn : List ℝ) (T : ℕ) :
    RAMState :=
  (step P O)^[T] (initState nIn rIn)

/-- `P` **halts within `T` steps** on `(nIn, rIn)` with oracle `O`. -/
def HaltsWithin (P : Program) (O : Oracle) (nIn : List ℕ) (rIn : List ℝ) (T : ℕ) : Prop :=
  IsHalted P (stateAt P O nIn rIn T)

/-- The **output set** `S ⊆ {0, …, m − 1}` read after `T` steps: `i ∈ S` iff the index cell
`N[i]` is non-zero. (A halted state no longer changes, so after halting this is the output.) -/
noncomputable def outputSet (P : Program) (O : Oracle) (nIn : List ℕ) (rIn : List ℝ) (T m : ℕ) :
    Finset (Fin m) :=
  open Classical in Finset.univ.filter (fun i : Fin m => (stateAt P O nIn rIn T).N i ≠ 0)

end IdentifyControl


