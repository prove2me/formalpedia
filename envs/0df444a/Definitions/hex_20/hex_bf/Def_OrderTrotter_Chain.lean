-- Prove2me | Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
-- name    : OrderTrotter_Chain
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:31.209956+00:00
-- url     : https://prove2.me/theorems/20bf21b6-1db8-5827-9f1a-0a9c7427b93d
-- title:
--   The 1D nearest-neighbour chain: qubits, operators, embedded local terms $H_j$, partial sums $H_{[a,b]}$, and $e^{-itX}$
-- statement:
--   The chain has $n$ local terms acting on $n+1$ qubits. Operators on $(\mathbb C^2)^{\otimes(n+1)}$ are the continuous linear endomorphisms of the Euclidean space with basis indexed by bit strings $\mathrm{Fin}(n+1)\to\mathrm{Fin}\,2$; their norm is the operator norm, i.e. the spectral norm, and $\star$ is the adjoint. For an $m$-qubit matrix $B$, $I^{\otimes(j-1)}\otimes B\otimes I^{\otimes(n+2-j-m)}$ places $B$ on qubits $j,\dots,j+m-1$. Given 2-qubit operators $h_j$, the local term is $H_j=I^{\otimes(j-1)}\otimes h_j\otimes I^{\otimes(n-j)}$ for $1\le j\le n$ ($H_j:=0$ for other labels), $H_{[a,b]}=\sum_{i=a}^bH_i$ ($0$ if $a>b$, Eq. (6)), $H_W=\sum_{i\in W}H_i$. The chain is Hermitian if every $h_j$ is; it is translation-invariant (Definition 4) when $h_j=h$ for all $j$ (statements then use the constant family). $e^{-itX}$ is the exponential of $-itX$.
--
--   **Formalization Note** `term n h j` is `embed n 2 j (h j)` for `1 ≤ j ≤ n`; `evol X t = exp(−i t X)`, so `evol X (−t) = e^{itX}`. Qubit $i$ (1-based) is coordinate $i-1$; the factor order of the tensor product only relabels basis vectors and changes no norm.
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Section II B and Definition 4, pp. 4-5

import Mathlib

set_option autoImplicit false

/-!
The 1D nearest-neighbour chain (arXiv:2610.03672v1, Section II B and Definition 4, pp. 4-5).

The chain has `n` local terms `H_1, …, H_n` acting on `n + 1` qubits; `H_j` acts on qubits
`j, j + 1` (1-based). The Hilbert space `(ℂ²)^{⊗(n+1)}` is the Euclidean space with orthonormal
basis indexed by bit strings `Fin (n + 1) → Fin 2` (qubit `i` is coordinate `i − 1`), and an
operator is a continuous linear endomorphism of it (`Op n`), whose norm is the operator norm
induced by the Euclidean norm, i.e. the spectral norm `‖·‖` of the paper.
-/

namespace OrderTrotter

/-- Computational-basis labels of `n + 1` qubits. -/
abbrev Qubits (n : ℕ) := Fin (n + 1) → Fin 2

/-- Operators on `(ℂ²)^{⊗(n+1)}`; `‖·‖` is the operator (spectral) norm and `star` the adjoint. -/
abbrev Op (n : ℕ) := EuclideanSpace ℂ (Qubits n) →L[ℂ] EuclideanSpace ℂ (Qubits n)

/-- Operators on `m` qubits as matrices indexed by bit strings `Fin m → Fin 2`. -/
abbrev QMat (m : ℕ) := Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ

/-- Two-qubit operators (`4 × 4` matrices on `(ℂ²)^{⊗2}`). -/
abbrev TwoQubit := QMat 2

/-- The bit of `x` at the 0-based qubit position `i` (junk `0` out of range). -/
def bit {n : ℕ} (x : Qubits n) (i : ℕ) : Fin 2 :=
  if h : i < n + 1 then x ⟨i, h⟩ else 0

open scoped Classical in
/-- `I^{⊗(j−1)} ⊗ B ⊗ I^{⊗(n+2−j−m)}` as a matrix: the `m`-qubit matrix `B` placed on the qubits
`j, j+1, …, j+m−1` (1-based) of the `(n+1)`-qubit chain, identity elsewhere. Meaningful for
`1 ≤ j` and `j + m − 1 ≤ n + 1`. -/
noncomputable def embedMat (n m j : ℕ) (B : QMat m) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun x y =>
    if ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + m ≤ (i : ℕ) + 1) → x i = y i then
      B (fun t => bit x (j - 1 + t)) (fun t => bit y (j - 1 + t))
    else 0

/-- `I^{⊗(j−1)} ⊗ B ⊗ I^{⊗(n+2−j−m)}` as an operator on `(ℂ²)^{⊗(n+1)}`. -/
noncomputable def embed (n m j : ℕ) (B : QMat m) : Op n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n m j B)

/-- The local term `H_j = I^{⊗(j−1)} ⊗ h_j ⊗ I^{⊗(n−j)}` of the chain with 2-qubit local
operators `h : ℕ → TwoQubit` (only `h 1, …, h n` are used); `H_j := 0` for a label `j ∉ {1,…,n}`. -/
noncomputable def term (n : ℕ) (h : ℕ → TwoQubit) (j : ℕ) : Op n :=
  if 1 ≤ j ∧ j ≤ n then embed n 2 j (h j) else 0

/-- `H_[a,b] := ∑_{i=a}^{b} H_i` (Eq. (6)); `0` when `a > b`. -/
noncomputable def Hsum (n : ℕ) (h : ℕ → TwoQubit) (a b : ℕ) : Op n :=
  ∑ i ∈ Finset.Icc a b, term n h i

/-- `H_W := ∑_{i ∈ W} H_i` for a window (finite set of labels) `W`. -/
noncomputable def Hwin (n : ℕ) (h : ℕ → TwoQubit) (W : Finset ℕ) : Op n :=
  ∑ i ∈ W, term n h i

/-- The local operators of the chain are Hermitian: `h_j† = h_j` for `1 ≤ j ≤ n`. -/
def IsHermitianChain (n : ℕ) (h : ℕ → TwoQubit) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → (h j).IsHermitian

/-- Real-time evolution `e^{−i t X}` in a complex topological algebra (`NormedSpace.exp`).
`e^{i t X}` is `evol X (−t)`. -/
noncomputable def evol {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (X : 𝔸) (t : ℝ) : 𝔸 :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • X)

end OrderTrotter


