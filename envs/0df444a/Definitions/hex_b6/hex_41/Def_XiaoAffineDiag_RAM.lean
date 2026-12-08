-- Prove2me | Definitions.hex_b6.hex_41.Def_XiaoAffineDiag_RAM
-- name    : XiaoAffineDiag_RAM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:08.084834+00:00
-- url     : https://prove2.me/theorems/b6415e98-2059-5563-adc4-faec4e9a9949
-- title:
--   Cost model: a randomized word RAM with oracle calls
-- statement:
--   The paper states its efficiency claims as "polynomial time" (Theorem 3), "polynomial cost per (attempted) sample … excluding classical decoding and evaluation of the postselection rule" (Theorems 6–7) and "$O(n^3T)$ per sample after preprocessing" (Section S4.3). It counts unit-cost operations on bits, indices and small-ring entries. This module fixes the machine on which these claims are stated.
--
--   **Machine.** A program is a finite list of instructions over integer memory cells $N[0],N[1],\dots$: constant, addition, subtraction, indirect load and store, branch on $<$, jump, a fair coin, an oracle call, and halt. There is no multiplication, division or bitwise instruction.
--
--   **Cost.** The word length $w=\lfloor\log_2(L+1)\rfloor+1$ is fixed by the input length $L$. An instruction touching the values $v_1,\dots,v_r$ costs $1+\lfloor\sum_t\mathrm{bits}(v_t)/w\rfloor$. So an operation on $O(\log L)$-bit numbers (bits, indices, $\mathbb Z_4$ or $\mathbb Z_8$ entries) costs $O(1)$, and longer numbers pay for their length: packing many entries into one cell is not free. A coin flip costs $1$.
--
--   **Oracles.** An oracle maps a query list to a random answer list. A call sends a block of memory to an oracle, writes the answer back, and costs $1$ plus the query and answer lengths plus their word charge. The oracle's own work is not counted. The noise sampler, the decoder and the postselection rule of the paper are oracles.
--
--   **Runs.** One step is a probability distribution over configurations, and a halted configuration is a fixed point. `RunsWithin` says that every configuration reachable in $B$ steps is halted and has accumulated cost at most $B$. `outLaw` is the law of the output list. Input: $N[0]$ holds the input length and $N[1..L]$ the input. Output: $N[0]$ holds the output length $k$ and $N[1..k]$ the output.
--
--   **Formalization Note** No published model fits. `CountingLLL.DetCount.Machine` has one fixed CSP oracle and no coins. `MatMulTimeLP.RealRAM` is a real RAM, whose unit-cost real arithmetic cannot express the exact dyadic outputs needed here. `QAlgorithms.Complexity` is a Turing-machine model with no oracle interface. Each would add or lose conditions, so this mission defines its own model.
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Theorems 3, 6, 7 (pp. 3, SM pp. 7-8) and Section S4.3 (SM pp. 9-10, PDF pp. 16-17): cost model fixed for the efficiency claims

import Mathlib

/-!
# Cost model: a randomized word RAM with oracle calls

arXiv:2610.03605v1 states its efficiency claims as "polynomial time" (Theorem 3, p. 3),
"polynomial cost per (attempted) sample … excluding classical decoding and evaluation of the
postselection rule" (Theorems 6–7, SM pp. 7–8) and "O(n³T) per sample after preprocessing"
(p. 2, Section S4.3, SM pp. 9–10), counting unit-cost operations on bits, indices and small-ring
entries. This file fixes the machine on which those claims are stated.

**The machine.** A program is a finite list of instructions. The memory is a sequence of integer
cells `mem : ℕ → ℤ`; operands of instructions are cell numbers written in the program, and arrays are
reached through `load`/`store`, whose address is the content of a cell. Instructions: integer
constant, addition, subtraction, indirect load and store, branch on `<`, jump, a fair coin, an
oracle call and halt. There is no multiplication, division or bit operation.

**Cost.** The *word length* `w = ⌊log₂(L + 1)⌋ + 1` is fixed by the input length `L`. An
instruction that reads or writes the integer values `v₁, …, v_r` costs
`1 + ⌊(Σ_t bits(v_t)) / w⌋` with `bits(v) = ⌊log₂ |v|⌋ + 1`: operations on numbers of
`O(log L)` bits (bits, indices, entries of `ℤ₄`, `ℤ₈`) cost `O(1)`, and an operation on a longer
number pays for its length in words, so no packing of many entries into one cell is free. A coin
flip costs `1`.

**Oracles.** `call o a len out` sends the list stored in the cells `N[a], …, N[a] + N[len] − 1` to
oracle number `o`, writes the answer list from cell `N[out]` on and its length into cell `len`.
It costs `1 +` (input length) `+` (answer length) `+` the word charge of all entries: the oracle's
own work is not counted. Oracles are randomized (`List ℤ → PMF (List ℤ)`); the noise sampler,
the decoder and the postselection rule of the paper are oracles.

**Runs.** One step is a probability distribution over configurations (coins and oracles are the
randomness); a halted configuration is a fixed point. `RunsWithin O P c₀ B` says that every
configuration reachable in `B` steps is halted and has accumulated cost at most `B`; `outLaw` is
then the law of the output list. Input convention: cell `0` holds the input length `L`, cells
`1, …, L` the input. Output convention: at halt, cell `0` holds the output length `k` and cells
`1, …, k` the output.
-/

namespace XiaoAffineDiag

/-- Instructions of the word RAM. `N[·]` denotes the memory.
* `const i c`: `N[i] := c`; `add i j k`, `sub i j k`: `N[i] := N[j] ± N[k]`.
* `load i j`: `N[i] := N[N[j]]`; `store i j`: `N[N[i]] := N[j]` (addresses `toNat`).
* `blt i j l`: if `N[i] < N[j]` go to `l`; `jmp l`.
* `coin i`: `N[i] := 0` or `1`, each with probability `1/2`.
* `call o a len out`: oracle `o` on the block of length `N[len]` starting at `N[a]`; the answer is
  written from `N[out]` on and its length into `N[len]`.
* `halt`. -/
inductive Instr where
  | const (i : ℕ) (c : ℤ)
  | add (i j k : ℕ)
  | sub (i j k : ℕ)
  | load (i j : ℕ)
  | store (i j : ℕ)
  | blt (i j l : ℕ)
  | jmp (l : ℕ)
  | coin (i : ℕ)
  | call (o a len out : ℕ)
  | halt
  deriving DecidableEq

/-- A program. -/
abbrev Program := List Instr

/-- A configuration: program counter, memory, accumulated cost and word length. -/
structure Config where
  pc : ℕ
  mem : ℕ → ℤ
  cost : ℕ
  word : ℕ

/-- Oracles: oracle number `o` answers a list with a random list. -/
abbrev Oracles := ℕ → List ℤ → PMF (List ℤ)

/-- Number of bits of an integer, `⌊log₂|v|⌋ + 1`. -/
def bitLen (v : ℤ) : ℕ := Nat.log2 v.natAbs + 1

/-- The charge `1 + ⌊(Σ bits)/w⌋` of an instruction touching the values `vs`. -/
def charge (w : ℕ) (vs : List ℤ) : ℕ := 1 + (vs.map bitLen).sum / w

/-- The block of `len` cells starting at `start`. -/
def readBlock (mem : ℕ → ℤ) (start len : ℕ) : List ℤ :=
  (List.range len).map fun t => mem (start + t)

/-- Write the list `l` into the cells `start, start + 1, …`. -/
def writeBlock (mem : ℕ → ℤ) (start : ℕ) (l : List ℤ) : ℕ → ℤ :=
  fun a => if start ≤ a ∧ a - start < l.length then l.getD (a - start) 0 else mem a

/-- One step of program `P` with oracles `O`. -/
noncomputable def step (O : Oracles) (P : Program) (c : Config) : PMF Config :=
  match P[c.pc]? with
  | none => PMF.pure c
  | some Instr.halt => PMF.pure c
  | some (Instr.const i v) =>
      PMF.pure { c with pc := c.pc + 1, mem := Function.update c.mem i v,
                        cost := c.cost + charge c.word [v] }
  | some (Instr.add i j k) =>
      PMF.pure { c with pc := c.pc + 1, mem := Function.update c.mem i (c.mem j + c.mem k),
                        cost := c.cost + charge c.word [c.mem j, c.mem k, c.mem j + c.mem k] }
  | some (Instr.sub i j k) =>
      PMF.pure { c with pc := c.pc + 1, mem := Function.update c.mem i (c.mem j - c.mem k),
                        cost := c.cost + charge c.word [c.mem j, c.mem k, c.mem j - c.mem k] }
  | some (Instr.load i j) =>
      PMF.pure { c with pc := c.pc + 1, mem := Function.update c.mem i (c.mem (c.mem j).toNat),
                        cost := c.cost + charge c.word [c.mem j, c.mem (c.mem j).toNat] }
  | some (Instr.store i j) =>
      PMF.pure { c with pc := c.pc + 1, mem := Function.update c.mem (c.mem i).toNat (c.mem j),
                        cost := c.cost + charge c.word [c.mem i, c.mem j] }
  | some (Instr.blt i j l) =>
      PMF.pure { c with pc := if c.mem i < c.mem j then l else c.pc + 1,
                        cost := c.cost + charge c.word [c.mem i, c.mem j] }
  | some (Instr.jmp l) => PMF.pure { c with pc := l, cost := c.cost + 1 }
  | some (Instr.coin i) =>
      (PMF.uniformOfFintype Bool).map fun b =>
        { c with pc := c.pc + 1, mem := Function.update c.mem i (if b then 1 else 0),
                 cost := c.cost + 1 }
  | some (Instr.call o a len out) =>
      let inp := readBlock c.mem (c.mem a).toNat (c.mem len).toNat
      (O o inp).map fun res =>
        { c with pc := c.pc + 1,
                 mem := Function.update (writeBlock c.mem (c.mem out).toNat res) len res.length,
                 cost := c.cost + inp.length + res.length + charge c.word (inp ++ res) }

/-- The law of the configuration after `t` steps. -/
noncomputable def runSteps (O : Oracles) (P : Program) (c₀ : Config) : ℕ → PMF Config
  | 0 => PMF.pure c₀
  | t + 1 => (runSteps O P c₀ t).bind (step O P)

/-- `c` is halted under `P`. -/
def IsHalted (P : Program) (c : Config) : Prop :=
  P[c.pc]? = none ∨ P[c.pc]? = some Instr.halt

/-- Every configuration reachable in `B` steps is halted and has cost at most `B`. -/
def RunsWithin (O : Oracles) (P : Program) (c₀ : Config) (B : ℕ) : Prop :=
  ∀ c ∈ (runSteps O P c₀ B).support, IsHalted P c ∧ c.cost ≤ B

/-- The initial configuration on input `x`: `N[0] = |x|`, `N[1..|x|] = x`, word length
`⌊log₂(|x| + 1)⌋ + 1`. -/
def initConfig (x : List ℤ) : Config where
  pc := 0
  mem := fun a => if a = 0 then (x.length : ℤ) else x.getD (a - 1) 0
  cost := 0
  word := Nat.log2 (x.length + 1) + 1

/-- The output list of a configuration: `N[1..N[0]]`. -/
def output (c : Config) : List ℤ := readBlock c.mem 1 (c.mem 0).toNat

/-- Law of the output list after `B` steps. -/
noncomputable def outLaw (O : Oracles) (P : Program) (c₀ : Config) (B : ℕ) : PMF (List ℤ) :=
  (runSteps O P c₀ B).map output

/-- Restart a configuration (for a second program run on the memory left by a first one):
program counter and cost are reset, memory and word length are kept. -/
def restart (c : Config) : Config := { c with pc := 0, cost := 0 }

/-- Expectation of a complex-valued function of the output under a law with finite support. -/
noncomputable def expectOut (μ : PMF (List ℤ)) (f : List ℤ → ℂ) : ℂ :=
  ∑' l, ((μ l).toReal : ℂ) * f l

/-- A deterministic program: no coin and no oracle call. -/
def IsDeterministic (P : Program) : Prop :=
  ∀ ins ∈ P, (∀ i, ins ≠ Instr.coin i) ∧ ∀ o a len out, ins ≠ Instr.call o a len out

/-- The oracle family with no oracle (every call answers the empty list). -/
noncomputable def noOracles : Oracles := fun _ _ => PMF.pure []

end XiaoAffineDiag


