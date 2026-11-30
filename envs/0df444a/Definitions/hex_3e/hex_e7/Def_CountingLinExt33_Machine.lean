-- Prove2me | Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine
-- name    : CountingLinExt33_Machine
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T03:14:05.982148+00:00
-- url     : https://prove2.me/theorems/3ee7de9c-2271-400f-9920-fbfc1f1b39a6
-- title:
--   Deterministic computation in $O^*(T)$ time and space on the logarithmic-cost RAM; input and output layouts
-- statement:
--   The paper states its running times as "deterministically in $O^*(T)$ time and space" and "in polynomial time" without naming a machine; $O^*(f(n))$ suppresses factors polynomial in $n$, the poset is "given by its comparability relation or by an acyclic directed graph whose transitive closure defines $<_P$", and "all counts in our dynamic programs fit in $O(n\log n)$ bits, so arithmetic operations on counts take polynomial time" (§2).
--
--   **Machine.** Programs run on the published deterministic **logarithmic-cost random access machine** (registers holding natural numbers; instructions: load a constant, add, truncated subtract, halve, indirect load and store, jump if zero, halt; one step costs $1$ plus the binary lengths of every address and value it reads or writes).
--
--   **Input.** The input list occupies registers $0,1,\dots$; all other registers are $0$. A poset is encoded by $n$, a tag, and the $n^2$ entries of either its strict order matrix or the adjacency matrix of a DAG whose transitive closure is $<_P$; a graph by $n$, a zero, and its adjacency matrix.
--
--   **Time and space.** The time of a halting run is its total logarithmic cost. The run uses **space at most $S$** if all registers that are ever nonzero lie in a finite set $s$, register $i$ never holds a value above $b_i$, and
--   $$\sum_{i\in s}\bigl(\ell(i)+\ell(b_i)\bigr)\le S,$$
--   where $\ell(v)$ is one plus the binary length of $v$. The input registers are counted. A program **runs within $T$** on an input if it halts within time $\lfloor T\rfloor$ and uses space at most $\lfloor T\rfloor$.
--
--   **$O^*(T)$.** For a class of posets and a bound $T(n,P)$, "$e(P)$ can be computed deterministically in $O^*(T)$ time and space" means: there are one program and constants $c,d$ such that on every valid encoding of an $n$-element poset $P$ of the class, the program runs within $c\,(n+1)^d\,T(n,P)$ and halts with $e(P)$ in register $0$. "In polynomial time" is the case $T=1$.
--
--   **Output.** A list is returned in registers $0,1,\dots$. A set is returned as its indicator list of length $n$, a function on $V$ as its list of values, and a partition of $C$ as a labelling of $V$ whose label classes on $C$ are the blocks.
--
--   **Formalization Note** The machine is the published `MinrankTW` RAM; this item adds the space measure, the polynomial factor `polyBound c d n` $=c(n+1)^d$, the predicates `RunsWithin` and `CountsInStarTime`, and the layouts. A unit-cost RAM on unbounded integers would be stronger than the paper's accounting, and a Turing machine loses factors that are not polynomial in $n$ when the running time is exponential, so neither is used. Polynomial time implies polynomial space in this model; `RunsWithin` bounds both by the same quantity.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §2 p. 2 (input representation, the $O^*$ notation, bit size of counts); Theorem 1 p. 1; Theorem 2 p. 2; Lemma 3 p. 3; Lemma 6 p. 7; Lemma 7 p. 8

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

set_option autoImplicit false

/-!
# The machine reading of "deterministically in `O*(T)` time and space" and "in polynomial time"

Keigo Oka, *Counting Linear Extensions Faster than `2^n`*, STOC 2027 submission #725 (October 2026),
§2 (p. 2): "We assume `P` is given by its comparability relation or by an acyclic directed graph
whose transitive closure defines `<_P`. … Throughout, `O*(f(n))` suppresses factors polynomial in
`n`. Since `e(P) ≤ n!`, all counts in our dynamic programs fit in `O(n log n)` bits, so arithmetic
operations on counts take polynomial time."

**Formalization Note.**
* **Machine.** The paper names no machine. Programs run on the published deterministic
  logarithmic-cost random access machine `MinrankTW` (registers `ℕ → ℕ`, instructions `const`,
  `add`, `sub`, `half`, `load`, `store`, `jz`, `halt`; one step costs `1` plus the binary lengths of
  every address and value it reads or writes). A unit-cost RAM on unbounded integers would be
  stronger than the paper's accounting, and a Turing machine loses factors that are not polynomial in
  `n` when the running time is exponential.
* **Input.** The input list is loaded into registers `0, 1, …`; all other registers are `0`. A poset
  is given by the published encoding `encodeOrder` (`n`, a tag, then the `n²` entries of either the
  strict order matrix or a DAG matrix whose transitive closure is `<_P`); a graph by `encodeGraph`.
* **Time.** The total logarithmic cost until halting (`MinrankTW.HaltsWithin`).
* **Space.** `SpaceWithin`: all registers that are ever nonzero lie in a finite set `s`, register
  `i` never holds more than `b i`, and `∑_{i ∈ s} (ℓ(i) + ℓ(b i)) ≤ S`, where `ℓ(v)` is one plus the
  binary length of `v`. Input registers count.
* **`O*`.** A factor polynomial in `n` is `c (n + 1)^d` for constants `c, d` fixed with the program.
* **Output.** A number is returned in register `0`; a list in registers `0, 1, …` (`OutputIs`).
-/

namespace CountingLinExt33

open MinrankTW CountingLinExt33.Main

/-- The memory holding the list `l` in registers `0, 1, …` and `0` elsewhere. -/
def inputMem (l : List ℕ) : ℕ → ℕ := fun i => l.getD i 0

/-- The run of `prog` from memory `mem` uses logarithmic space at most `S`. -/
def SpaceWithin (prog : List Instr) (mem : ℕ → ℕ) (S : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (b : ℕ → ℕ),
    (∀ t i, (run prog ⟨0, mem⟩ t).mem i ≠ 0 → i ∈ s) ∧
    (∀ t i, (run prog ⟨0, mem⟩ t).mem i ≤ b i) ∧
    ∑ i ∈ s, (logLen i + logLen (b i)) ≤ S

/-- On `input`, the program halts within logarithmic cost `T`, uses logarithmic space at most `T`,
and its final memory satisfies `Q`. -/
def RunsWithin (prog : List Instr) (input : List ℕ) (T : ℝ) (Q : (ℕ → ℕ) → Prop) : Prop :=
  HaltsWithin prog (inputMem input) ⌊T⌋₊ Q ∧ SpaceWithin prog (inputMem input) ⌊T⌋₊

/-- The polynomial factor `c (n + 1)^d`. -/
noncomputable def polyBound (c d n : ℕ) : ℝ := (c : ℝ) * ((n : ℝ) + 1) ^ d

/-- "For posets satisfying `dom`, `e(P)` can be computed deterministically in `O*(T)` time and
space": one program and one polynomial factor; on every valid encoding of a poset `P` on `n`
elements satisfying `dom`, the program halts with `e(P)` in register `0` within time and space
`c (n + 1)^d · T(n, P)`. -/
def CountsInStarTime (dom : (n : ℕ) → PartialOrder (Fin n) → Prop)
    (T : (n : ℕ) → PartialOrder (Fin n) → ℝ) : Prop :=
  ∃ (prog : List Instr) (c d : ℕ),
    ∀ (n : ℕ) (P : PartialOrder (Fin n)) (a : OrderInput n), ValidInput P a → dom n P →
      RunsWithin prog (encodeOrder a) (polyBound c d n * T n P)
        (fun mem => mem 0 = extensionCount P)

/-- The final memory holds the list `out` in registers `0, 1, …`. -/
def OutputIs (mem : ℕ → ℕ) (out : List ℕ) : Prop :=
  ∀ i, i < out.length → mem i = out.getD i 0

/-- The indicator list of a set: entry `i` is `1` if `i ∈ B` and `0` otherwise. -/
def indicator {n : ℕ} (B : Finset (Fin n)) : List ℕ :=
  (List.finRange n).map (fun i => if i ∈ B then 1 else 0)

/-- The list of values `f 0, …, f (n − 1)`. -/
def tabulate {n : ℕ} (f : Fin n → ℕ) : List ℕ := (List.finRange n).map f

/-- The blocks defined by a labelling of `C`: the nonempty sets `{w ∈ C : lab w = lab v}`. -/
def labelBlocks {n : ℕ} (C : Finset (Fin n)) (lab : Fin n → ℕ) : Finset (Finset (Fin n)) :=
  C.image (fun v => C.filter (fun w => lab w = lab v))

end CountingLinExt33


