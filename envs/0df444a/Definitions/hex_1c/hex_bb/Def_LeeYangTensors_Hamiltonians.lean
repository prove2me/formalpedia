-- Prove2me | Definitions.hex_1c.hex_bb.Def_LeeYangTensors_Hamiltonians
-- name    : LeeYangTensors_Hamiltonians
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:45.975479+00:00
-- url     : https://prove2.me/theorems/1cbbe2be-2e6c-5ce8-b29f-89659fd7ea71
-- title:
--   Suzuki-Fisher and EPR-like Hamiltonians, Gibbs states, sorted spectra and parity sectors
-- statement:
--   Many-body objects of Section 5. Qubits sit on the vertices $V=\{1,\dots,n\}$ of an interaction graph $G=(V,E)$.
--
--   1. A **Suzuki-Fisher Hamiltonian** (Definition 2) is
--   $$
--   H=-\sum_{(i,j)\in E}\bigl(J^x_{ij}X_iX_j+J^y_{ij}Y_iY_j+J^z_{ij}Z_iZ_j\bigr)-\sum_{i\in V}\bigl(\mu^x_iX_i+\mu^y_iY_i+\mu^z_iZ_i\bigr)
--   $$
--   with real coefficients such that $J^z_{ij}\ge\max\{|J^x_{ij}|,|J^y_{ij}|\}$ on every edge and $\mu^z_i\ge0$ on every vertex. $SF(n)$ is the set of all such $n$-qubit Hamiltonians, for all graphs on $n$ vertices.
--   2. $e^{-\beta H}$ is the matrix exponential and $\rho=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$ the **Gibbs state**.
--   3. The **particle number operator** is $N=\sum_{i\in V}|1\rangle\langle1|_i$.
--   4. With the unnormalized vector $|\phi_s\rangle=|00\rangle+s|11\rangle$, the **EPR-like Hamiltonian** is $H_s=-\sum_{(i,j)\in E}|\phi_s\rangle\langle\phi_s|_{i,j}$.
--   5. The **star graph** joins vertex $1$ to every other vertex and has no other edges.
--   6. For a square matrix, $\lambda_1\le\lambda_2\le\cdots$ denote its eigenvalues counted with multiplicity (roots of the characteristic polynomial), and the **even** and **odd sectors** are its restrictions to the spans of the even-weight and odd-weight basis vectors.
--
--   **Formalization Note** Edges are the pairs $(i,j)$ with $i<j$ adjacent in a `SimpleGraph (Fin n)`, each counted once; vertex $1$ of the paper is `0`. Sorted eigenvalues take real parts of the characteristic roots; for the Hermitian matrices to which they are applied these are exactly the eigenvalues. The parity sectors are submatrices on the even- and odd-weight strings; since $H_s$ commutes with $Z^{\otimes n}$ they are its restrictions to the two invariant subspaces.
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Section 5: Eqs. (53)-(56) and Definition 2 p. 17; Gibbs state p. 17; N p. 19; Eqs. (63)-(64) p. 20; star graph and Eq. (71) p. 23

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

/-!
Many-body Hamiltonians of arXiv:2602.03605v1, Section 5 (pp. 16-23): Suzuki-Fisher
Hamiltonians (Definition 2), Gibbs states, the particle number operator, EPR-like
Hamiltonians `H_s` (Eqs. (63)-(64)), the star graph, and sorted eigenvalues with
multiplicity together with the even/odd parity sectors (Eq. (71)).
-/

namespace LeeYangTensors

open ComplexConjugate

noncomputable section

open Classical in
/-- The edges of a simple graph on `V = {0,…,n-1}`, each listed once as a pair `(i, j)`
with `i < j`. -/
def edgePairs {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)

/-- The Hamiltonian of Eqs. (53)-(55) on the interaction graph `G`:
`H = −∑_{(i,j)∈E} (J^x_{ij} X_iX_j + J^y_{ij} Y_iY_j + J^z_{ij} Z_iZ_j) − ∑_i (μ^x_i X_i + μ^y_i Y_i + μ^z_i Z_i)`
with real coefficients (edge coefficients are read at the pair `(i, j)`, `i < j`). -/
def sfHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) (Jx Jy Jz : Fin n → Fin n → ℝ)
    (μx μy μz : Fin n → ℝ) : QubitMatrix n :=
  -(∑ p ∈ edgePairs G,
      ((Jx p.1 p.2 : ℂ) • (onQubit p.1 pauliX * onQubit p.2 pauliX)
        + (Jy p.1 p.2 : ℂ) • (onQubit p.1 pauliY * onQubit p.2 pauliY)
        + (Jz p.1 p.2 : ℂ) • (onQubit p.1 pauliZ * onQubit p.2 pauliZ)))
  - ∑ i, ((μx i : ℂ) • onQubit i pauliX + (μy i : ℂ) • onQubit i pauliY
            + (μz i : ℂ) • onQubit i pauliZ)

/-- The Suzuki-Fisher conditions of Definition 2: on every edge the `ZZ` coupling is
ferromagnetic and dominating, `J^z_{ij} ≥ max{|J^x_{ij}|, |J^y_{ij}|}` (Eq. (56)), and every
magnetic `Z`-field is non-negative, `μ^z_i ≥ 0`. -/
def IsSFData {n : ℕ} (G : SimpleGraph (Fin n)) (Jx Jy Jz : Fin n → Fin n → ℝ)
    (μz : Fin n → ℝ) : Prop :=
  (∀ p ∈ edgePairs G, max |Jx p.1 p.2| |Jy p.1 p.2| ≤ Jz p.1 p.2) ∧ ∀ i, 0 ≤ μz i

/-- Definition 2: `H ∈ SF(n)` iff `H` has the form (53)-(55) for some interaction graph on
`n` vertices and real coefficients satisfying the Suzuki-Fisher conditions. -/
def IsSF {n : ℕ} (H : QubitMatrix n) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (Jx Jy Jz : Fin n → Fin n → ℝ) (μx μy μz : Fin n → ℝ),
    IsSFData G Jx Jy Jz μz ∧ H = sfHamiltonian G Jx Jy Jz μx μy μz

/-- The matrix exponential `e^{−βH}`. -/
def expNeg (β : ℝ) {n : ℕ} (H : QubitMatrix n) : QubitMatrix n :=
  NormedSpace.exp (-(β : ℂ) • H)

/-- The thermal Gibbs state `ρ = e^{−βH} / Tr(e^{−βH})`. -/
def gibbsState (β : ℝ) {n : ℕ} (H : QubitMatrix n) : QubitMatrix n :=
  (Matrix.trace (expNeg β H))⁻¹ • expNeg β H

/-- The particle number operator `N = ∑_{i ∈ V} |1⟩⟨1|_i` (Section 5.3). -/
def numberOp (n : ℕ) : QubitMatrix n :=
  ∑ i, onQubit i proj1

/-- The unnormalized two-qubit vector `|φ_s⟩ = |00⟩ + s|11⟩` (Eq. (64)). -/
def phiS (s : ℝ) : Fin 2 × Fin 2 → ℂ :=
  fun b => if b = (0, 0) then 1 else if b = (1, 1) then (s : ℂ) else 0

/-- The two-qubit operator `|φ_s⟩⟨φ_s|`. -/
def phiProj (s : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => phiS s a * conj (phiS s b)

/-- The EPR-like Hamiltonian (63): `H_s = −∑_{(i,j)∈E} |φ_s⟩⟨φ_s|_{i,j}`. -/
def eprLikeHam {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ) : QubitMatrix n :=
  -(∑ p ∈ edgePairs G, onPair p.1 p.2 (phiProj s))

/-- The star graph: vertex `0` (the paper's vertex 1) is joined to every other vertex, and
there are no other edges. -/
def starGraph (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i _ => i.val = 0)

/-- The eigenvalues of a square complex matrix with algebraic multiplicity (the roots of its
characteristic polynomial), real parts, sorted in non-decreasing order. For a Hermitian matrix
these are its eigenvalues `λ_1 ≤ λ_2 ≤ ⋯` counted with multiplicity. -/
def eigsAsc {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : List ℝ :=
  (A.charpoly.roots.map Complex.re).sort (· ≤ ·)

/-- `λ_j`, the `j`-th smallest eigenvalue (`j = 1, 2, …`) counted with multiplicity. -/
def eigAsc {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (j : ℕ) : ℝ :=
  (eigsAsc A).getD (j - 1) 0

/-- Restriction of an `n`-qubit matrix to the even-weight subspace (the span of `|x⟩` with
`|x|` even), as a matrix indexed by the even-weight bit strings. -/
def evenSector {n : ℕ} (A : QubitMatrix n) :
    Matrix {x : Fin n → Fin 2 // Even (hammingWeight x)}
      {x : Fin n → Fin 2 // Even (hammingWeight x)} ℂ :=
  A.submatrix Subtype.val Subtype.val

/-- Restriction of an `n`-qubit matrix to the odd-weight subspace. -/
def oddSector {n : ℕ} (A : QubitMatrix n) :
    Matrix {x : Fin n → Fin 2 // Odd (hammingWeight x)}
      {x : Fin n → Fin 2 // Odd (hammingWeight x)} ℂ :=
  A.submatrix Subtype.val Subtype.val

end

end LeeYangTensors


