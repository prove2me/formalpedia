-- Prove2me | Definitions.hex_2a.hex_de.Def_PQNormIPM1352_Main_RealRAM
-- name    : PQNormIPM1352_Main_RealRAM
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-04T15:07:33.466919+00:00
-- url     : https://prove2.me/theorems/2adef0f8-636f-5399-9f8a-af97db3ac717
-- title:
--   A real RAM with explicit memory and the SDD-solver oracle (every memory access charged by the interpreter)
-- statement:
--   A real RAM with explicit memory, together with the SDD-solver oracle of Theorem 2 of the paper. It is the machine on which the running time of Theorem 1 is restated.
--
--   **The machine.** A program is a finite list of instructions. The memory has two banks of cells: real cells $R[0],R[1],\dots$ holding real numbers and index cells $N[0],N[1],\dots$ holding natural numbers. The operands of an instruction are cell numbers written in the program text; an array is reached only through the load and store instructions, whose address is the content of an index cell. The instructions are:
--
--   - real arithmetic on real cells: a rational literal, $+$, $-$, $\times$, $\div$, the real power $a^b$, and the logarithm;
--   - load and store for both banks ($R[i]:=R[N[j]]$, $R[N[i]]:=R[j]$, and the same for index cells);
--   - index arithmetic: a literal, addition and truncated subtraction, and the conversion of an index to a real;
--   - branches: on $R[i]\le R[j]$, on $N[i]<N[j]$, and an unconditional jump;
--   - counting: $N[i]:=\lceil R[j]\rceil$ (and $0$ for a negative real), at cost $\lceil R[j]\rceil+1$;
--   - the solver oracle: *build* makes one call $\mathrm{STSolve}(L,\delta)$ for a square matrix $L$ given by three arrays in memory (rows, columns, values of its listed entries) and returns a handle; *apply* applies a built operator to a vector stored in memory and writes the result to memory;
--   - halt.
--
--   **Cost.** Every executed instruction costs one unit, with three exceptions: counting costs $\lceil R[j]\rceil+1$; a build with $\ell$ listed entries costs $1+\ell$ plus the build cost of the oracle's outcome; an application of an operator of dimension $D$ costs $1+2D$ plus the application cost of the outcome. The solver is the only source of randomness, so one step is a probability distribution over configurations. A configuration records the accumulated cost, and a halted configuration does not change. The **expected running time** is the supremum over $t$ of the expected cost accumulated in the first $t$ steps; when it is finite the run halts with probability one, and it equals the expected total cost.
--
--   **Input layout.** For a sparse non-negative matrix $A\in\mathbb R^{m\times n}$ with $s$ listed entries, exponents $p,q$, accuracy $\varepsilon$ and an address `base`: $N[0]=m$, $N[1]=n$, $N[2]=s$, $R[0]=p$, $R[1]=q$, $R[2]=\varepsilon$; entry $k<s$ has its row in $N[\text{base}+2k]$, its column in $N[\text{base}+2k+1]$ and its value in $R[\text{base}+k]$. All other cells are $0$.
--
--   **Formalization Note** The earlier cost model of this mission (`PQNormIPM1352_Main_Prog`) writes a program as a Lean term and charges index work through `tick` nodes placed in the program text; its interpreter cannot check that every array access carries its tick. Yu-Fang Chen, Kai-Min Chung, Shih-Han Hung and Yi Lee pointed this out with a concrete witness (one charged tick for a list lookup that visits $t+1$ cells). In the present machine the only way to touch memory is an instruction, and the interpreter `stepPMF` charges it. The solver interface, its outcomes, its contract (`SatisfiesContract`) and the three non-unit charges are those of the earlier model, unchanged. There is no floor or ceiling at unit cost, no bit operation and no index multiplication, so a real cell cannot be used to pack an array. Lean's conventions $x/0=0$, $\log x$ for $x\le0$ and the real power are the semantics of the corresponding instructions; a program can test the arguments first with a branch.
-- source:
--   Marco Pirazzini, Daniel Spielman, A Fast and Accurate Algorithm for the p → q Norm of Sparse Non-Negative Matrices, STOC 2027 submission #1352 (October 2026), Theorem 1, printed p. 1 (PDF p. 2); Theorem 2, p. 4; §3, p. 7

import Mathlib
import Definitions.hex_62.hex_df.Def_PQNormIPM1352_Main_Prog
import Definitions.hex_f0.hex_00.Def_PQNormIPM1352_Main_Sparse

/-!
# A real RAM with explicit memory and the SDD-solver oracle

Pirazzini–Spielman, STOC 2027 submission #1352. The paper fixes no machine model. The definition
`Def_PQNormIPM1352_Main_Prog` charges index work through `tick` nodes placed in the program text, so
its interpreter cannot check that every array access is paid for (observation of Yu-Fang Chen,
Kai-Min Chung, Shih-Han Hung and Yi Lee). This file fixes a machine in which the interpreter itself
charges every operation, memory accesses included.

**The machine.** A program is a finite list of instructions. The memory has two banks of cells,
reals `R : ℕ → ℝ` and indices `N : ℕ → ℕ`. Operands of instructions are cell numbers written in the
program; arrays are reached through `rload/rstore/nload/nstore`, whose address is the content of an
index cell. Every executed instruction costs one unit, with three exceptions, which are the charges
of the earlier model:

* `count i j` sets `N[i] := ⌈R[j]⌉₊` and costs `⌈R[j]⌉₊ + 1` (counting up; there is no unit-cost
  floor or ceiling);
* `build h n len ra ca va d` is one call `STSolve(L, δ)` of the solver oracle, where `L` is the
  `N[n] × N[n]` matrix whose `N[len]` entries are stored in three arrays: rows in the index cells
  from address `N[ra]`, columns in the index cells from `N[ca]`, values in the real cells from
  `N[va]`; `δ = R[d]`. The handle of the built operator is written to `N[h]`. Cost
  `1 + N[len] + buildCost`;
* `apply h b o` applies the operator with handle `N[h]`, of dimension `D`, to the vector stored in
  the real cells from address `N[b]` and writes the result to the real cells from `N[o]`. Cost
  `1 + 2 D + applyCost`. With an invalid handle nothing is written and the cost is `1`.

Real arithmetic is `+ − × ÷`, real power and logarithm on real cells (the primitives of the earlier
model), with rational literals. `ntor` converts an index to a real. There is no conversion from a
real to an index other than `count`, no bit operation and no index multiplication. A program
counter outside the program acts as `halt`. The solver oracle is the only source of randomness, so
one step is a probability distribution over configurations.

**Time.** A configuration carries the cost accumulated so far; a halted configuration is a fixed
point of `stepPMF`. `expectedTime` is the supremum over `t` of the expected accumulated cost after
`t` steps. Since every step of a configuration that is not halted costs at least one unit, a finite
`expectedTime` implies that the run halts with probability one, and `expectedTime` is then the
expected total cost of the run.
-/

open Matrix
open scoped ENNReal

namespace PQNormIPM1352.Main

/-- An instruction of the real RAM. `R[·]` and `N[·]` are the real and the index cells.
* `rconst i c`: `R[i] := c` (rational literal).
* `rbin o i j k`: `R[i] := R[j] o R[k]` for `o ∈ {+, −, ×, ÷, real power}`.
* `rlog i j`: `R[i] := log R[j]`.
* `rload i j`: `R[i] := R[N[j]]`; `rstore i j`: `R[N[i]] := R[j]`.
* `ntor i j`: `R[i] := (N[j] : ℝ)`.
* `nconst i m`: `N[i] := m`; `nadd/nsub i j k`: `N[i] := N[j] ± N[k]` (truncated subtraction).
* `nload i j`: `N[i] := N[N[j]]`; `nstore i j`: `N[N[i]] := N[j]`.
* `rble i j l`: if `R[i] ≤ R[j]` go to `l`; `nblt i j l`: if `N[i] < N[j]` go to `l`; `jmp l`.
* `count i j`: `N[i] := ⌈R[j]⌉₊`, at cost `⌈R[j]⌉₊ + 1`.
* `build h n len ra ca va d`, `apply h b o`: the solver oracle (see the module comment).
* `halt`. -/
inductive Instr where
  | rconst (i : ℕ) (c : ℚ)
  | rbin (o : BinOp) (i j k : ℕ)
  | rlog (i j : ℕ)
  | rload (i j : ℕ)
  | rstore (i j : ℕ)
  | ntor (i j : ℕ)
  | nconst (i m : ℕ)
  | nadd (i j k : ℕ)
  | nsub (i j k : ℕ)
  | nload (i j : ℕ)
  | nstore (i j : ℕ)
  | rble (i j l : ℕ)
  | nblt (i j l : ℕ)
  | jmp (l : ℕ)
  | count (i j : ℕ)
  | build (h n len ra ca va d : ℕ)
  | apply (h b o : ℕ)
  | halt

/-- A program: a finite list of instructions. -/
abbrev RamProgram := List Instr

/-- A configuration: program counter, the two banks of cells, the operators built so far (indexed
by their handles) and the cost accumulated so far. -/
structure Config where
  pc : ℕ
  R : ℕ → ℝ
  N : ℕ → ℕ
  store : Store
  cost : ℕ

/-- The configuration is halted under `P`: the current instruction is `halt`, or the program
counter is outside `P`. -/
def IsHalted (P : RamProgram) (c : Config) : Prop :=
  P[c.pc]? = none ∨ P[c.pc]? = some Instr.halt

/-- The entry list read by `build`: `len` triples (row, column, value) taken from the index cells
at `ra + k`, `ca + k` and the real cell at `va + k`, `k < len`. -/
def memEntries (c : Config) (len ra ca va : ℕ) : List (ℕ × ℕ × ℝ) :=
  (List.range len).map fun k => (c.N (ra + k), c.N (ca + k), c.R (va + k))

/-- Write the vector `w` of length `D` to the real cells `o, o + 1, …, o + D − 1`. -/
def writeVec {D : ℕ} (R : ℕ → ℝ) (o : ℕ) (w : Fin D → ℝ) : ℕ → ℝ :=
  fun a => if h : o ≤ a ∧ a - o < D then w ⟨a - o, h.2⟩ else R a

/-- One step of `P`: a probability distribution over the next configuration. A halted
configuration is unchanged; every other step adds its charge to `cost`. -/
noncomputable def stepPMF (S : Solver) (P : RamProgram) (c : Config) : PMF Config :=
  match P[c.pc]? with
  | none => PMF.pure c
  | some Instr.halt => PMF.pure c
  | some (Instr.rconst i q) =>
      PMF.pure { c with pc := c.pc + 1, R := Function.update c.R i (q : ℝ), cost := c.cost + 1 }
  | some (Instr.rbin o i j k) =>
      PMF.pure { c with pc := c.pc + 1, R := Function.update c.R i (o.denote (c.R j) (c.R k)),
                        cost := c.cost + 1 }
  | some (Instr.rlog i j) =>
      PMF.pure { c with pc := c.pc + 1, R := Function.update c.R i (Real.log (c.R j)),
                        cost := c.cost + 1 }
  | some (Instr.rload i j) =>
      PMF.pure { c with pc := c.pc + 1, R := Function.update c.R i (c.R (c.N j)),
                        cost := c.cost + 1 }
  | some (Instr.rstore i j) =>
      PMF.pure { c with pc := c.pc + 1, R := Function.update c.R (c.N i) (c.R j),
                        cost := c.cost + 1 }
  | some (Instr.ntor i j) =>
      PMF.pure { c with pc := c.pc + 1, R := Function.update c.R i (c.N j : ℝ),
                        cost := c.cost + 1 }
  | some (Instr.nconst i m) =>
      PMF.pure { c with pc := c.pc + 1, N := Function.update c.N i m, cost := c.cost + 1 }
  | some (Instr.nadd i j k) =>
      PMF.pure { c with pc := c.pc + 1, N := Function.update c.N i (c.N j + c.N k),
                        cost := c.cost + 1 }
  | some (Instr.nsub i j k) =>
      PMF.pure { c with pc := c.pc + 1, N := Function.update c.N i (c.N j - c.N k),
                        cost := c.cost + 1 }
  | some (Instr.nload i j) =>
      PMF.pure { c with pc := c.pc + 1, N := Function.update c.N i (c.N (c.N j)),
                        cost := c.cost + 1 }
  | some (Instr.nstore i j) =>
      PMF.pure { c with pc := c.pc + 1, N := Function.update c.N (c.N i) (c.N j),
                        cost := c.cost + 1 }
  | some (Instr.rble i j l) =>
      PMF.pure { c with pc := if c.R i ≤ c.R j then l else c.pc + 1, cost := c.cost + 1 }
  | some (Instr.nblt i j l) =>
      PMF.pure { c with pc := if c.N i < c.N j then l else c.pc + 1, cost := c.cost + 1 }
  | some (Instr.jmp l) => PMF.pure { c with pc := l, cost := c.cost + 1 }
  | some (Instr.count i j) =>
      PMF.pure { c with pc := c.pc + 1, N := Function.update c.N i ⌈c.R j⌉₊,
                        cost := c.cost + (⌈c.R j⌉₊ + 1) }
  | some (Instr.build h n len ra ca va d) =>
      (S.build (c.N n)
          (entriesMatrix (c.N n) (memEntries c (c.N len) (c.N ra) (c.N ca) (c.N va)))
          (c.R d)).map fun o =>
        { c with pc := c.pc + 1, N := Function.update c.N h c.store.length,
                 store := c.store ++ [⟨c.N n, o⟩],
                 cost := c.cost + (1 + c.N len + o.buildCost) }
  | some (Instr.apply h b o) =>
      match c.store[c.N h]? with
      | none => PMF.pure { c with pc := c.pc + 1, cost := c.cost + 1 }
      | some ⟨D, out⟩ =>
          PMF.pure { c with pc := c.pc + 1,
                            R := writeVec c.R (c.N o) (out.P *ᵥ fun i : Fin D => c.R (c.N b + i)),
                            cost := c.cost + (1 + 2 * D + out.applyCost) }

/-- The distribution of the configuration after `t` steps. -/
noncomputable def runSteps (S : Solver) (P : RamProgram) (c₀ : Config) : ℕ → PMF Config
  | 0 => PMF.pure c₀
  | t + 1 => (runSteps S P c₀ t).bind (stepPMF S P)

/-- The expected running time from `c₀`: the supremum over `t` of the expected cost accumulated
after `t` steps (`⊤` if these are unbounded). -/
noncomputable def expectedTime (S : Solver) (P : RamProgram) (c₀ : Config) : ℝ≥0∞ :=
  ⨆ t : ℕ, ∑' c : Config, runSteps S P c₀ t c * (c.cost : ℝ≥0∞)

/-- The initial configuration for the input `(A, p, q, ε)` with the entry arrays placed at address
`base`: `N[0] = m`, `N[1] = n`, `N[2] = s`; `R[0] = p`, `R[1] = q`, `R[2] = ε`; for `k < s` the
row and the column of entry `k` are in `N[base + 2k]` and `N[base + 2k + 1]` and its value is in
`R[base + k]`. All other cells are `0`, no operator is built and the cost is `0`. The cells below
`base` other than the six named ones are free working cells, so `base ≥ 3` is assumed by the
statements that use this layout. -/
noncomputable def initConfig (base : ℕ) (A : SparseInput) (p q ε : ℝ) : Config where
  pc := 0
  R := fun a =>
    if a = 0 then p else if a = 1 then q else if a = 2 then ε
    else if base ≤ a ∧ a - base < A.s then (A.entries.getD (a - base) (0, 0, 0)).2.2 else 0
  N := fun a =>
    if a = 0 then A.m else if a = 1 then A.n else if a = 2 then A.s
    else if base ≤ a ∧ (a - base) / 2 < A.s then
      (if (a - base) % 2 = 0 then (A.entries.getD ((a - base) / 2) (0, 0, 0)).1
       else (A.entries.getD ((a - base) / 2) (0, 0, 0)).2.1)
    else 0
  store := []
  cost := 0

end PQNormIPM1352.Main


