-- Prove2me | Definitions.hex_1e.hex_7e.Def_SparseHamSim_HardFamily
-- name    : SparseHamSim_HardFamily
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:53:56.208282+00:00
-- url     : https://prove2.me/theorems/1e7ec182-d451-5a34-a714-50c69403d8df
-- title:
--   The hard family $H_X$, its split $H_1^X+H_2^X$, its oracle, and quantum query algorithms
-- statement:
--   Fix a positive integer $N$ and $X=(X_1,\dots,X_N)\in\{0,1\}^N$. The space has basis $|k,j\rangle$, $k\in\{0,1\}$, $j\in\{0,\dots,N\}$. $H_X$ has the nonzero entries
--   $$\langle k',j+1|H_X|k,j\rangle=\langle k,j|H_X|k',j+1\rangle=\tfrac12\sqrt{(N-j)(j+1)}\quad\text{exactly when }k\oplus k'=X_{j+1}$$
--   (p. 5). $H_1^X$ keeps the couplings with $j$ even and $H_2^X$ those with $j$ odd (Corollary 1, p. 5).
--
--   The **Problem 2 black box** $f_X(x,i)=(y,H_X(x,y))$ of the 2-sparse $H_X$ lists, for $x=|k,j\rangle$, first the neighbour at level $j-1$ (if $j\ge1$, else the one at level $j+1$) and second the neighbour at level $j+1$ when $1\le j<N$; an absent neighbour gives $(x,0)$.
--
--   A **quantum query algorithm** acts on a system register $|k,j\rangle$, a query register $|x,i,z\rangle$ ($z$ in the group $\{0,1\}\times\mathbb Z_{N+1}$) and a finite workspace. It starts in an $X$-independent unit state, applies an $X$-independent unitary $U_0$, then $T$ times the oracle $|x,i,z\rangle\mapsto|x,i,z\oplus y_X(x,i)\rangle$ (or its inverse), each followed by an $X$-independent unitary. $y_X(x,i)$ is the position returned by $f_X(x,i)$; the entry returned with it is a fixed function of $x$ and $y$. $T$ is the number of queries. The **reduced state** of the system register is the partial trace over the other registers.
--
--   **Formalization Note** $X_{j+1}$ is `X ⟨j, _⟩`; $k$ is a Boolean. The neighbour order puts absent neighbours last, as Problem 2 requires.
-- source:
--   Berry, Ahokas, Cleve, Sanders, Efficient quantum algorithms for simulating sparse Hamiltonians, arXiv:quant-ph/0508139v2, Section IV, proofs of Theorem 3 and Corollary 1, pp. 4–5; Problem 2, p. 2

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_e8.hex_e3.Def_SparseHamSim_ProductFormula
import Definitions.hex_2e.hex_b5.Def_SparseHamSim_SparseOracle

/-!
# The hard family `H_X` of Theorem 3 and Corollary 1, its oracle, and quantum query algorithms

Berry, Ahokas, Cleve, Sanders, arXiv:quant-ph/0508139v2, Section IV, proof of Theorem 3 and of
Corollary 1 (pp. 4–5), Problem 2's oracle (p. 2).

* `N` is a positive integer and `X = (X_1, …, X_N) ∈ {0,1}^N` is `X : Fin N → Bool`, with the
  paper's `X_{j+1}` written `X ⟨j, _⟩` (`0 ≤ j < N`).
* The system basis is `|k, j⟩`, `k ∈ {0,1}` (a `Bool`, `false = 0`), `j ∈ {0, …, N}`
  (`Sys N = Bool × Fin (N+1)`, dimension `2(N+1)`).
* `hX N X` has the nonzero entries `⟨k', j+1|H_X|k, j⟩ = ⟨k, j|H_X|k', j+1⟩ = √((N−j)(j+1))/2`
  exactly when `k ⊕ k' = X_{j+1}` (p. 5). `hxEven`/`hxOdd` keep the couplings between the levels
  `j, j+1` with `j` even / odd: the paper's `H_1`, `H_2` of Corollary 1 (p. 5).
* `fX N X` is the Problem 2 black box of the 2-sparse `H_X`: for `x = |k, j⟩`, index `0` (the
  paper's `i = 1`) is the neighbour at level `j − 1` if `j ≥ 1`, else the one at level `j + 1`;
  index `1` (`i = 2`) is the neighbour at level `j + 1` when `1 ≤ j < N`, and `(x, 0)` otherwise.
  This order satisfies Problem 2's convention that the absent neighbours come last.
* Quantum queries: the total register is `Ω N W = Sys N × (Sys N × Fin 2 × Sys N) × W`: the
  system register `|k, j⟩`, a query register `|x, i, z⟩` and a finite workspace `W`. The oracle is
  the standard reversible form `|x, i, z⟩ ↦ |x, i, z ⊕ y_X(x, i)⟩` with `y_X(x, i)` the first
  component of `f_X(x, i)` and `⊕` the group law of `Bool × ZMod (N+1)` (xor, addition modulo
  `N + 1`); its inverse subtracts. The second component of `f_X(x, i)` (the matrix entry) is the
  fixed function `H_X(x, y)` of `x` and `y = y_X(x, i)`, which is `√((N−j')(j'+1))/2` (`j'` the
  lower level) if `y ≠ x` and `0` if `y = x`, whatever `X` is; so this oracle carries exactly the
  information of `f_X`.
* A quantum query algorithm (`QueryAlg`) is an `X`-independent unit start state on `Ω N W`, an
  `X`-independent unitary `U_0`, and a list of `T` steps, each applying the oracle (or its
  inverse, as the step's flag says) followed by an `X`-independent unitary. Its query count is
  `T`. `reducedSys` is the reduced density matrix of the system register.
-/

namespace SparseHamSim

open Matrix

/-- The system basis `|k, j⟩`, `k ∈ {0,1}`, `j ∈ {0, …, N}` (p. 5). -/
abbrev Sys (N : ℕ) := Bool × Fin (N + 1)

/-- The coupling `√((N − j)(j + 1))/2` between the levels `j` and `j + 1` (p. 4). -/
noncomputable def coupling (N j : ℕ) : ℝ := Real.sqrt (((N : ℝ) - j) * ((j : ℝ) + 1)) / 2

/-- `X_{j+1}` for `0 ≤ j < N` (0-indexed: `X ⟨j, _⟩`); the value `false` for `j ≥ N` is never
used, since every coupling requires `j < N`. -/
def xBit (N : ℕ) (X : Fin N → Bool) (j : ℕ) : Bool := if h : j < N then X ⟨j, h⟩ else false

/-- The couplings of `H_X` between the levels `j` and `j + 1` for those `j` with `keep j`:
entry `(a, b)` is `√((N−j)(j+1))/2` when `{a, b} = {|k, j⟩, |k', j+1⟩}` with `k ⊕ k' = X_{j+1}`
and `keep j`, else `0`. -/
noncomputable def hxCouplings (N : ℕ) (X : Fin N → Bool) (keep : ℕ → Bool) :
    Matrix (Sys N) (Sys N) ℂ := fun a b =>
  if b.2.val < N ∧ a.2.val = b.2.val + 1 ∧ xor a.1 b.1 = xBit N X b.2.val ∧
      keep b.2.val = true then (coupling N b.2.val : ℂ)
  else if a.2.val < N ∧ b.2.val = a.2.val + 1 ∧ xor a.1 b.1 = xBit N X a.2.val ∧
      keep a.2.val = true then (coupling N a.2.val : ℂ)
  else 0

/-- The Hamiltonian `H_X` of the proof of Theorem 3 (p. 5): two weighted paths on
`|0, j⟩`, `|1, j⟩` that cross over where `X_{j+1} = 1`. -/
noncomputable def hX (N : ℕ) (X : Fin N → Bool) : Matrix (Sys N) (Sys N) ℂ :=
  hxCouplings N X (fun _ => true)

/-- Corollary 1's `H_1` (p. 5): the couplings `⟨k', j+1|H_1|k, j⟩` of `H_X` with `j` even. -/
noncomputable def hxEven (N : ℕ) (X : Fin N → Bool) : Matrix (Sys N) (Sys N) ℂ :=
  hxCouplings N X (fun j => j % 2 == 0)

/-- Corollary 1's `H_2` (p. 5): the couplings `⟨k', j+1|H_2|k, j⟩` of `H_X` with `j` odd. -/
noncomputable def hxOdd (N : ℕ) (X : Fin N → Bool) : Matrix (Sys N) (Sys N) ℂ :=
  hxCouplings N X (fun j => j % 2 == 1)

/-- The pair `(H_1, H_2)` of Corollary 1, indexed by `Fin 2` (`0 ↦ H_1`, `1 ↦ H_2`). -/
noncomputable def hxPair (N : ℕ) (X : Fin N → Bool) : Fin 2 → Matrix (Sys N) (Sys N) ℂ :=
  ![hxEven N X, hxOdd N X]

/-- The neighbour of `|k, j⟩` at level `j + 1`: `|k ⊕ X_{j+1}, j + 1⟩`. -/
def nbUp (N : ℕ) (X : Fin N → Bool) (x : Sys N) (h : x.2.val < N) : Sys N :=
  (xor x.1 (X ⟨x.2.val, h⟩), ⟨x.2.val + 1, by omega⟩)

/-- The neighbour of `|k, j⟩` at level `j − 1`: `|k ⊕ X_j, j − 1⟩`. -/
def nbDown (N : ℕ) (X : Fin N → Bool) (x : Sys N) (h : 0 < x.2.val) : Sys N :=
  (xor x.1 (X ⟨x.2.val - 1, by have := x.2.isLt; omega⟩), ⟨x.2.val - 1, by omega⟩)

/-- The neighbour order of the oracle (Problem 2 convention: present neighbours first). Index
`0`: the neighbour at level `j − 1` if `j ≥ 1`, else at level `j + 1` (if `j < N`), else `x`.
Index `1`: the neighbour at level `j + 1` if `1 ≤ j < N`, else `x`. -/
def neighbour (N : ℕ) (X : Fin N → Bool) (x : Sys N) (i : Fin 2) : Sys N :=
  if i = 0 then
    if h : 0 < x.2.val then nbDown N X x h
    else if h' : x.2.val < N then nbUp N X x h' else x
  else
    if h : 0 < x.2.val ∧ x.2.val < N then nbUp N X x h.2 else x

/-- The Problem 2 black box of `H_X`: `f_X(x, i) = (y, H_X(x, y))` with `y` the `i`-th neighbour
(`(x, 0)` when there is none, since `H_X` has zero diagonal). -/
noncomputable def fX (N : ℕ) (X : Fin N → Bool) (x : Sys N) (i : Fin 2) : Sys N × ℂ :=
  (neighbour N X x i, hX N X x (neighbour N X x i))

/-- The group law `⊕` of the answer register `Bool × ZMod (N+1)`: xor and addition mod `N + 1`. -/
def addSys {N : ℕ} (a b : Sys N) : Sys N := (xor a.1 b.1, a.2 + b.2)

/-- The total register: system `|k, j⟩`, query register `|x, i, z⟩`, workspace `W`. -/
abbrev Ω (N : ℕ) (W : Type) := Sys N × (Sys N × Fin 2 × Sys N) × W

/-- The oracle of `H_X` on the total register: `|s⟩|x, i, z⟩|w⟩ ↦ |s⟩|x, i, z ⊕ y_X(x, i)⟩|w⟩`
(`inv = false`), or its inverse `z ↦ z ⊖ y_X(x, i)` (`inv = true`); a permutation matrix. -/
noncomputable def oracleMat (N : ℕ) (X : Fin N → Bool) (W : Type) [DecidableEq W] (inv : Bool) :
    Matrix (Ω N W) (Ω N W) ℂ := fun a b =>
  if a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ a.2.1.1 = b.2.1.1 ∧ a.2.1.2.1 = b.2.1.2.1 ∧
      (if inv then addSys a.2.1.2.2 (neighbour N X b.2.1.1 b.2.1.2.1) = b.2.1.2.2
       else a.2.1.2.2 = addSys b.2.1.2.2 (neighbour N X b.2.1.1 b.2.1.2.1))
  then 1 else 0

/-- A quantum query algorithm for the family `H_X` (Theorem 3): an `X`-independent unit start
state and unitaries, interleaved with `T = steps.length` oracle calls (each step applies the
oracle, or its inverse if the flag is `true`, and then the step's unitary). -/
structure QueryAlg (N : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  init : Ω N W → ℂ
  init_unit : IsUnitVec init
  U0 : Matrix (Ω N W) (Ω N W) ℂ
  U0_unitary : U0 ∈ Matrix.unitaryGroup (Ω N W) ℂ
  steps : List (Bool × Matrix (Ω N W) (Ω N W) ℂ)
  steps_unitary : ∀ p ∈ steps, p.2 ∈ Matrix.unitaryGroup (Ω N W) ℂ

namespace QueryAlg

variable {N : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The number of oracle calls `T`. -/
def numQueries (A : QueryAlg N W) : ℕ := A.steps.length

/-- The final state `U_T O_X U_{T−1} ⋯ O_X U_0 |init⟩` for the input `X`. -/
noncomputable def finalState (A : QueryAlg N W) (X : Fin N → Bool) : Ω N W → ℂ :=
  A.steps.foldl (fun v p => p.2 *ᵥ (oracleMat N X W p.1 *ᵥ v)) (A.U0 *ᵥ A.init)

end QueryAlg

/-- The reduced density matrix of the system register `|k, j⟩` of a vector on `Ω N W`
(partial trace over the query register and the workspace). -/
noncomputable def reducedSys {N : ℕ} {W : Type} [Fintype W] (v : Ω N W → ℂ) :
    Matrix (Sys N) (Sys N) ℂ := fun a b =>
  ∑ r : (Sys N × Fin 2 × Sys N) × W, v (a, r) * star (v (b, r))

/-- The basis vector `|0, 0⟩`. -/
noncomputable def e00 (N : ℕ) : Sys N → ℂ := Pi.single (false, 0) 1

end SparseHamSim


