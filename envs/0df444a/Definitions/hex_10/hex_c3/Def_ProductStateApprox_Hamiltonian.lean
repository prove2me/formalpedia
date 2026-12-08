-- Prove2me | Definitions.hex_10.hex_c3.Def_ProductStateApprox_Hamiltonian
-- name    : ProductStateApprox_Hamiltonian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:09.687015+00:00
-- url     : https://prove2.me/theorems/10c344b4-e833-54e7-947f-f917cede1b59
-- title:
--   Edge averages, expansion, blocks, two-local and weighted Hamiltonians, ground energy, product states, the swap Hamiltonian
-- statement:
--   Objects of Eqs. (1)-(3), (10), Theorems 3 and 6, Corollaries 4 and 7 and Section 2.1.4.
--
--   * The constraint graph is a simple graph $G$ on the qudits $[n]$. `edgeAvg G f` is the uniform average $\mathbb E_{(i,j)\in E}f(i,j)$ over the edges, computed as the average over the $2|E|$ oriented edges (the same number when $f$ is symmetric).
--   * The **expansion** of a set $S$ is $\Phi_G(S)=\Pr_{(u,v)\in E}[v\notin S\mid u\in S]$ for a uniformly random oriented edge (3).
--   * A partition of $[n]$ into blocks $V_b=B^{-1}(b)$, $b\in[n/m]$, of size $m$ is a block map all of whose fibres have $m$ elements. $\bar\Phi_G=\mathbb E_b\Phi_G(V_b)$, $\bar I=\mathbb E_bI(V_b:V_{-b})_\rho=\mathbb E_b[S(\rho^{V_b})+S(\rho^{V_{-b}})-S(\rho)]$ (Theorem 6), and $\mathbb E_bS(V_b)_\psi$ for a pure state $\psi$ (Corollary 7), all uniform over the $n/m$ blocks.
--   * A unit vector has $\langle v|v\rangle=1$; its energy is $\langle v|H|v\rangle=\operatorname{tr}(H|v\rangle\langle v|)$. The **ground-state energy** is $e_0(H)=\min\{\langle\psi|H|\psi\rangle:\langle\psi|\psi\rangle=1\}$ (2).
--   * Product vectors $|\phi_1\rangle\otimes\dots\otimes|\phi_n\rangle$ and block-product vectors $|\phi_1\rangle^{V_1}\otimes\dots\otimes|\phi_{n/m}\rangle^{V_{n/m}}$.
--   * A Hamiltonian term is Hermitian with operator norm (largest singular value) $\|h\|\le1$; a term on the qudits $\{i,j\}$ acts as $h\otimes I$.
--   * Corollaries 4 and 7: $H=\mathbb E_{(i,j)\in E}H_{i,j}=\frac2{nD}\sum_{(i,j)\in E}H_{i,j}$, one term per edge.
--   * Eq. (10): $H=\sum_{i,j}G_{i,j}H_{i,j}$; $\pi_j=\sum_iG_{i,j}$ and $A_{i,j}=G_{i,j}/\pi_j$ (p. 8).
--   * Section 2.1.4: the swap $F_{i,j}$ of the qudits $i,j$, the Hamiltonian $H=\mathbb E_{i\ne j}F_{i,j}=\frac1{n(n-1)}\sum_{i\ne j}F_{i,j}$ on $n$ qudits of dimension $d=n$, and the antisymmetric vector $|\psi\rangle=\frac1{\sqrt{n!}}\sum_{\pi\in S_n}\operatorname{sgn}(\pi)|\pi(1)\rangle\otimes\dots\otimes|\pi(n)\rangle$.
--
--   **Formalization Note** $e_0$ is the infimum of the energies of unit vectors; on a nonempty index set this set is nonempty and bounded, and the infimum is attained (the least eigenvalue of a Hermitian $H$). The operator norm is Mathlib's $\ell^2$ operator norm on matrices. When $\pi_j=0$, $A_{i,j}=G_{i,j}/0$ is $0$ in Lean; then $G_{\cdot,j}=0$, so any convention gives the same $A_{i,j}$ wherever $G_{i,j}\ne0$ and the same $\operatorname{tr}[A^2]$. The terms of Eq. (10) are indexed by all ordered pairs; for $i=j$ the term acts on qudit $i$ alone.
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Eqs. (1)-(3) (pp. 2-5), Theorems 3, 6, Corollaries 4, 7 (pp. 6-7), Eq. (10) and p. 8, Section 2.1.4 (p. 12)

import Mathlib
import Definitions.hex_f7.hex_e1.Def_ProductStateApprox_Quantum

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-!
# Graphs, expansion, blocks, two-local Hamiltonians, ground energy, product states

Brandão, Harrow, arXiv:1310.0017v2, Eqs. (1)–(3) (pp. 2–5), Theorems 3, 6 and Corollaries 4, 7
(pp. 6–7), Eq. (10) and the definitions of `π`, `A` before Theorem 8 (pp. 7–8), and the swap
example of Section 2.1.4 (p. 12).

* The constraint graph is a simple graph `G` on the qudits `Fin n`. `edgeAvg G f` is the uniform
  average `E_{(i,j)∈E} f(i,j)` over the edges, written as the average over the `2|E|` oriented
  edges (equal to the average over the `|E|` edges when `f` is symmetric).
* `expansion G S = Pr_{(u,v)∈E}[v ∉ S | u ∈ S]` for a uniformly random oriented edge (3).
* A partition into blocks `V_b = B⁻¹(b)` of size `m` is a block map `B : Fin n → Fin (n/m)` all
  of whose fibres have `m` elements; `Φ̄_G = E_b Φ_G(V_b)` and `Ī = E_b I(V_b : V_{−b})_ρ`
  (Theorem 6), and `E_b S(V_b)_ψ` (Corollary 7).
* `e0(H) = min{⟨ψ|H|ψ⟩ : ⟨ψ|ψ⟩ = 1}` (2), the least eigenvalue.
* A two-local term `h` on the qudits `{i, j}` is embedded as `h ⊗ I` (`embedS`).
* Eq. (10): `H = Σ_{i,j} G_{i,j} H_{i,j}` for a matrix `G ≥ 0` with entries summing to one;
  `π_j = Σ_i G_{i,j}` and `A_{i,j} = G_{i,j}/π_j` (p. 8).
-/

variable {n d : ℕ}

/-- The uniform average `E_{(i,j)∈E} f(i, j)` over the edges of a simple graph, computed over the
`2|E|` oriented edges `(i, j)` with `i ∼ j`. -/
noncomputable def edgeAvg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, if G.Adj i j then f i j else 0) / (2 * (G.edgeFinset.card : ℝ))

/-- The **expansion** of a set of vertices (3): `Φ_G(S) = Pr_{(u,v)∈E}[v ∉ S | u ∈ S]` for a
uniformly random oriented edge `(u, v)`. -/
noncomputable def expansion (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    ℝ :=
  ((Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S).card : ℝ) /
    ((Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ p.1 ∈ S).card : ℝ)

/-- The block `V_b = {a : B a = b}` of a block map. -/
def block {β : Type} [Fintype β] [DecidableEq β] (B : Fin n → β) (b : β) : Finset (Fin n) :=
  Finset.univ.filter fun a => B a = b

/-- `B` partitions the vertices into blocks `V_b = B⁻¹(b)` each of size `m`. -/
def IsBlockPartition {β : Type} [Fintype β] [DecidableEq β] (B : Fin n → β) (m : ℕ) : Prop :=
  ∀ b, (block B b).card = m

/-- The average expansion of the blocks `Φ̄_G = E_{b∈[n/m]} Φ_G(V_b)` (Theorem 6). -/
noncomputable def avgBlockExpansion {m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Fin n → Fin (n / m)) : ℝ :=
  (1 / ((n / m : ℕ) : ℝ)) * ∑ b, expansion G (block B b)

/-- The average mutual information of the blocks with their complements
`Ī = E_{b∈[n/m]} I(V_b : V_{−b})_ρ = E_b [S(ρ^{V_b}) + S(ρ^{V_{−b}}) − S(ρ)]` (Theorem 6), in nats. -/
noncomputable def avgBlockMI {m : ℕ} (B : Fin n → Fin (n / m))
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) : ℝ :=
  (1 / ((n / m : ℕ) : ℝ)) * ∑ b,
    (entropy (margS (Q := fun _ : Fin n => Fin d) (block B b) ρ) +
      entropy (margS (Q := fun _ : Fin n => Fin d) (block B b)ᶜ ρ) - entropy ρ)

/-- The average entanglement entropy of the blocks in the pure state `ψ`,
`E_{b∈[n/m]} S(V_b)_ψ = E_b S(tr_{V_{−b}} |ψ⟩⟨ψ|)` (Corollary 7), in nats. -/
noncomputable def avgBlockEntropy {m : ℕ} (B : Fin n → Fin (n / m)) (ψ : (Fin n → Fin d) → ℂ) :
    ℝ :=
  (1 / ((n / m : ℕ) : ℝ)) * ∑ b,
    entropy (margS (Q := fun _ : Fin n => Fin d) (block B b) (Matrix.vecMulVec ψ (star ψ)))

/-- A unit vector: `⟨v|v⟩ = 1`. -/
def IsUnitVec {ι : Type} [Fintype ι] (v : ι → ℂ) : Prop :=
  star v ⬝ᵥ v = 1

/-- The energy `⟨v|H|v⟩ = tr(H |v⟩⟨v|)` (real part). -/
noncomputable def energy {ι : Type} [Fintype ι] (H : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (H *ᵥ v)).re

/-- The **ground-state energy** (2): `e0(H) = min{⟨ψ|H|ψ⟩ : ⟨ψ|ψ⟩ = 1}`, the least eigenvalue of a
Hermitian `H` (the infimum is attained in finite dimension). -/
noncomputable def groundEnergy {ι : Type} [Fintype ι] (H : Matrix ι ι ℂ) : ℝ :=
  sInf {e | ∃ v : ι → ℂ, IsUnitVec v ∧ e = energy H v}

/-- The product vector `|φ_1⟩ ⊗ ⋯ ⊗ |φ_n⟩` of single-qudit vectors. -/
def prodVec {V : Type} [Fintype V] (φ : V → Fin d → ℂ) : (V → Fin d) → ℂ :=
  fun x => ∏ i, φ i (x i)

/-- The block-product vector `|φ_1⟩^{V_1} ⊗ ⋯ ⊗ |φ_{n/m}⟩^{V_{n/m}}` of vectors on the blocks
`V_b = B⁻¹(b)`. -/
def blockVec {β : Type} [Fintype β] [DecidableEq β] (B : Fin n → β)
    (φ : ∀ b : β, ({a // B a = b} → Fin d) → ℂ) : (Fin n → Fin d) → ℂ :=
  fun x => ∏ b, φ b (fun a => x a.1)

open scoped Matrix.Norms.L2Operator in
/-- A **Hamiltonian term**: Hermitian with operator norm (largest singular value) `‖h‖ ≤ 1`
(Eq. (1) and Section 1.2). -/
def IsTwoLocalTerm {S : Type} [Fintype S] [DecidableEq S] (h : Matrix S S ℂ) : Prop :=
  h.IsHermitian ∧ ‖h‖ ≤ 1

/-- The Hamiltonian of Corollaries 4 and 7:
`H = E_{(i,j)∈E} H_{i,j} = (2/(nD)) Σ_{(i,j)∈E} H_{i,j}`, one term `h i j` (acting on the qudits
`i`, `j`) for each edge `{i, j}`, `i < j`. -/
noncomputable def regularHamiltonian (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ)
    (h : ∀ i j : Fin n, Matrix ({v // v ∈ ({i, j} : Finset (Fin n))} → Fin d)
      ({v // v ∈ ({i, j} : Finset (Fin n))} → Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ((2 : ℂ) / ((n : ℂ) * (D : ℂ))) •
    ∑ i, ∑ j, if G.Adj i j ∧ i < j then embedS {i, j} (h i j) else 0

/-- `π_j = Σ_i G_{i,j}` (p. 8). -/
def piVec (G : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun j => ∑ i, G i j

/-- The random-walk matrix `A_{i,j} = G_{i,j} / π_j` (p. 8). -/
noncomputable def walkMatrix (G : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => G i j / piVec G j

/-- The weighted Hamiltonian (10): `H = Σ_{i,j} G_{i,j} H_{i,j}`, `H_{i,j}` acting on the qudits
`i, j` (on qudit `i` alone when `i = j`). -/
noncomputable def weightedHamiltonian (G : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j : Fin n, Matrix ({v // v ∈ ({i, j} : Finset (Fin n))} → Fin d)
      ({v // v ∈ ({i, j} : Finset (Fin n))} → Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ i, ∑ j, ((G i j : ℝ) : ℂ) • embedS {i, j} (h i j)

/-- The swap operator `F_{i,j}` exchanging the qudits `i` and `j` of `(ℂ^d)^{⊗n}`:
`F_{i,j} |y⟩ = |y ∘ (i j)⟩` (Section 2.1.4, p. 12). -/
def swapOp (i j : Fin n) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  fun x y => if x = y ∘ Equiv.swap i j then 1 else 0

/-- The swap Hamiltonian `H = E_{i≠j} F_{i,j} = (1/(n(n−1))) Σ_{i≠j} F_{i,j}` on `n` qudits of
dimension `d = n` (Section 2.1.4, p. 12). -/
noncomputable def swapHamiltonian (n : ℕ) : Matrix (Fin n → Fin n) (Fin n → Fin n) ℂ :=
  ((1 : ℂ) / ((n : ℂ) * ((n : ℂ) - 1))) •
    ∑ i, ∑ j, if i ≠ j then swapOp (d := n) i j else 0

/-- The antisymmetric state `|ψ⟩ = (1/√n!) Σ_{π∈S_n} sgn(π) |π(1)⟩ ⊗ ⋯ ⊗ |π(n)⟩` of `n` qudits of
dimension `n` (Section 2.1.4, p. 12). -/
noncomputable def antisymVec (n : ℕ) : (Fin n → Fin n) → ℂ :=
  fun x => (1 / (Real.sqrt (n.factorial : ℝ) : ℂ)) *
    ∑ π : Equiv.Perm (Fin n), if x = ⇑π then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0

end ProductStateApprox


