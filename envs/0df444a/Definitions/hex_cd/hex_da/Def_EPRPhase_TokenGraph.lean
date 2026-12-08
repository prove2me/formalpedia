-- Prove2me | Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph
-- name    : EPRPhase_TokenGraph
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:35.827018+00:00
-- url     : https://prove2.me/theorems/cdda31c1-ac90-586e-8f79-ea9191bd60e2
-- title:
--   Token graphs (Definition 3) of $K_{L,L-1}$, $M_{k,L}$, $\tilde M_L$, $C_{j,k}$, $W_k$, $N_{k,L}$, ordered eigenvalues, irreducible and primitive matrices
-- statement:
--   Appendix C.3 (pp. 34–37).
--   - Definition 3: the $k$-th token graph $T_k(G)$ has the $k$-subsets of the vertices as vertices, $A\sim B$ iff $A\triangle B=\{a,b\}$ with $a\in A$, $b\in B$ and $(a,b)$ an edge of $G$.
--   - $K_{L,L-1}$ is the complete bipartite graph with left side of $L$ and right side of $L-1$ vertices.
--   - $M_{k,L}=aD(T_k(K_{L,L-1}))+A(T_k(K_{L,L-1}))$ (degree and adjacency matrices); $\tilde M_L$ is the block sum over $0\le k\le L-1$.
--   - $C_{j,k}$ is the set of $k$-subsets with exactly $j$ left vertices; $W_k$ is the span of the indicator vectors of $C_{j,k}$, $0\le j\le k$.
--   - $N_{k,L}$ is the $(k+1)\times(k+1)$ symmetric tridiagonal matrix with diagonal $d_j=a\big((k-j)(L-j)+j(L-1-(k-j))\big)$ and off-diagonal $\beta_j=\sqrt{(j+1)(j-k+L)(k-j)(L-j)}$ (p. 37 prints $d_j=a\,d_{j,j}$; the diagonal is $a$ times the degree $d_{j,k}$ of Claim 6, as on pp. 36 and 38).
--   - $\lambda_1\ge\lambda_2\ge\cdots$ are the eigenvalues with multiplicity (roots of the characteristic polynomial in decreasing order).
--   - A nonnegative square matrix is irreducible if for all $i,j$ some power has a positive $(i,j)$ entry, and primitive if some power is entrywise positive.
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Appendix C.3.2–C.3.3, pp. 34–37

import Mathlib

/-!
# Token graphs of `K_{L,L−1}` and the matrices of Appendix C.3

Marwaha and Sud, arXiv:2604.13026v1, Appendix C.3.2–C.3.5 (pp. 34–42): Definition 3 (token graphs,
p. 34), `M_{k,L} = aD(T_k(K_{L,L−1})) + A(T_k(K_{L,L−1}))` and `M̃_L` (p. 35), the parts `C_{j,k}`
(p. 35), the vectors `c_{j,k}` and `W_k` (p. 36), and the tridiagonal matrix `N_{k,L}` (p. 37).

Conventions.
* `K_{L,L−1}` is `completeBipartiteGraph (Fin L) (Fin (L−1))` on `Fin L ⊕ Fin (L−1)`: the left side
  has `L` vertices, the right side `L − 1` (`n′ = 2L − 1`).
* Definition 3: the vertices of `T_k(G)` are the `k`-subsets of the vertex set; `A ~ B` iff
  `A △ B = {a, b}` with `a ∈ A`, `b ∈ B` and `(a, b)` an edge of `G`.
* `D` and `A` are the degree and adjacency matrices (real), so `M_{k,L} = a·D + A`.
* `M̃_L` is the block-diagonal matrix with blocks `M_{k,L}`, `0 ≤ k ≤ L − 1`.
* `C_{j,k}` is the set of `k`-subsets with exactly `j` left vertices; `W_k` is spanned by the
  indicator vectors of the `C_{j,k}`, `0 ≤ j ≤ k` (`c_{j,k}` is the normalized indicator; the
  normalization does not change the span).
* `N_{k,L}` is the `(k+1) × (k+1)` symmetric tridiagonal matrix with diagonal
  `d_j = a((k − j)(L − j) + j(L − 1 − (k − j)))` and off-diagonal
  `β_j = √((j+1)(j−k+L)(k−j)(L−j))` (indices `0, …, k`). The diagonal is `a` times the degree
  `d_{j,k}` of Claim 6 (p. 36 and the proof of Claim 9, p. 38); p. 37 prints `d_j := a d_{j,j}`, an
  index typo.
* `eigDesc A i` is the `i`-th largest eigenvalue (index from `0`, with multiplicity) of a real
  matrix whose characteristic polynomial splits over `ℝ` (every real symmetric matrix): the roots of
  the characteristic polynomial sorted decreasingly. `λ₁ = eigDesc A 0`, `λ₂ = eigDesc A 1`.
* Irreducible and primitive (Claim 3, p. 35) are the standard Perron–Frobenius notions for a
  nonnegative square matrix: irreducible if for all `i, j` some power `A^m` (`m ≥ 0`) has
  `(A^m)_{ij} > 0` (its digraph is strongly connected); primitive if one power `A^m` has every
  entry `> 0`.
-/

noncomputable section

open Matrix

namespace EPRPhase

open Classical in
/-- The `i`-th largest eigenvalue (from `0`, with multiplicity) of a real matrix: the `i`-th entry of
the roots of the characteristic polynomial sorted decreasingly (`0` past the end). -/
def eigDesc {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ℕ) : ℝ :=
  (A.charpoly.roots.sort (· ≥ ·)).getD i 0

/-- The vertices of the `k`-th token graph: the `k`-subsets of `V`. -/
abbrev KSet (V : Type*) (k : ℕ) := {A : Finset V // A.card = k}

/-- Definition 3 (p. 34): the `k`-th token graph `T_k(G)`. -/
def tokenGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : SimpleGraph (KSet V k) :=
  SimpleGraph.fromRel fun A B =>
    ∃ a b, symmDiff A.1 B.1 = {a, b} ∧ a ∈ A.1 ∧ b ∈ B.1 ∧ G.Adj a b

/-- The complete bipartite graph `K_{L,L−1}` (left side `Fin L`, right side `Fin (L−1)`). -/
abbrev KLL (L : ℕ) : SimpleGraph (Fin L ⊕ Fin (L - 1)) :=
  completeBipartiteGraph (Fin L) (Fin (L - 1))

/-- The vertices of `T_k(K_{L,L−1})`. -/
abbrev TokV (L k : ℕ) := KSet (Fin L ⊕ Fin (L - 1)) k

open Classical in
/-- `M_{k,L} = a·D(T_k(K_{L,L−1})) + A(T_k(K_{L,L−1}))` (p. 35). -/
def Mmat (a : ℝ) (L k : ℕ) : Matrix (TokV L k) (TokV L k) ℝ :=
  a • Matrix.diagonal (fun A => ((tokenGraph (KLL L) k).degree A : ℝ)) +
    (tokenGraph (KLL L) k).adjMatrix ℝ

/-- `M̃_L = aD(T̃_L) + A(T̃_L)`: the block sum of `M_{k,L}` over `0 ≤ k ≤ L − 1` (p. 35). -/
def Mtilde (a : ℝ) (L : ℕ) : Matrix (Σ k : Fin L, TokV L k) (Σ k : Fin L, TokV L k) ℝ :=
  Matrix.blockDiagonal' fun k : Fin L => Mmat a L k

/-- The number of tokens on the left side. -/
def leftCount {L k : ℕ} (A : TokV L k) : ℕ :=
  (A.1.filter fun x => x.isLeft = true).card

/-- The part `C_{j,k}`: the `k`-subsets with exactly `j` tokens on the left (p. 35). -/
def partC (L k j : ℕ) : Finset (TokV L k) :=
  Finset.univ.filter fun A => leftCount A = j

/-- `W_k = span{c_{j,k} : 0 ≤ j ≤ k}` (p. 36), spanned by the indicator vectors of the parts. -/
def Wspan (L k : ℕ) : Submodule ℝ (TokV L k → ℝ) :=
  Submodule.span ℝ
    (Set.range fun j : Fin (k + 1) => fun A : TokV L k => if leftCount A = j.val then (1 : ℝ) else 0)

/-- The diagonal entry `d_j = a((k − j)(L − j) + j(L − 1 − (k − j)))` of `N_{k,L}`. -/
def Ndiag (a : ℝ) (L k j : ℕ) : ℝ :=
  a * (((k : ℝ) - j) * ((L : ℝ) - j) + (j : ℝ) * ((L : ℝ) - 1 - ((k : ℝ) - j)))

/-- The off-diagonal entry `β_j = √((j+1)(j−k+L)(k−j)(L−j))` of `N_{k,L}`. -/
def Noff (L k j : ℕ) : ℝ :=
  Real.sqrt (((j : ℝ) + 1) * ((j : ℝ) - k + L) * ((k : ℝ) - j) * ((L : ℝ) - j))

/-- `N_{k,L}` (p. 37): the `(k+1) × (k+1)` symmetric tridiagonal matrix with diagonal `d_j` and
off-diagonal `β_j`. -/
def Nmat (a : ℝ) (L k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun i j =>
  if i = j then Ndiag a L k i.val
  else if j.val = i.val + 1 then Noff L k i.val
  else if i.val = j.val + 1 then Noff L k j.val
  else 0

/-- A nonnegative square matrix is irreducible: for all `i, j` some power has a positive `(i, j)`
entry (Claim 3, p. 35). -/
def IsIrreducibleMat {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j : ι, ∃ m : ℕ, 0 < (A ^ m) i j

/-- A nonnegative square matrix is primitive: some power has every entry positive (Claim 3,
p. 35). -/
def IsPrimitiveMat {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ m : ℕ, ∀ i j : ι, 0 < (A ^ m) i j

end EPRPhase


