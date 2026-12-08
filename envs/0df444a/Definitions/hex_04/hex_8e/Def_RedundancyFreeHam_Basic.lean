-- Prove2me | Definitions.hex_04.hex_8e.Def_RedundancyFreeHam_Basic
-- name    : RedundancyFreeHam_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:55.69287+00:00
-- url     : https://prove2.me/theorems/048e3ba8-ca26-5b92-bd44-d3e0d7e3f51e
-- title:
--   Pauli strings, redundancy-free families, canonical realization, Gibbs states, entropy, partial transpose
-- statement:
--   A system of qubits indexed by a finite set $Q$ has computational basis $\{0,1\}^Q$. The single-qubit Paulis are $I,X,Y,Z$, and a **Pauli string** $P:Q\to\{I,X,Y,Z\}$ is the Hermitian operator $\bigotimes_{q}\sigma_{P(q)}$. Two Pauli strings anticommute iff their symplectic product (the number of qubits where both act by different non-identity Paulis) is odd; the **anticommutation graph** of a family has an edge between anticommuting members, and its maximum degree is the anticommutation degree $d$.
--
--   A family of operators $O_i$ is **redundancy-free** (Eq. (1)) if
--
--   $$\operatorname{Tr}(O_{i_1}O_{i_2}\cdots O_{i_k})=0$$
--
--   for every word $i_1\cdots i_k$ in which some index occurs an odd number of times. A family of Pauli strings is **Pauli redundancy-free** if no nonempty product of distinct members is a scalar multiple of the identity, i.e. the X- and Z-labels of every nonempty subfamily do not sum to zero modulo 2. The **canonical realization** (Eq. (2)) of a graph $G$ on vertices $1,\dots,m$ is
--
--   $$O_i=X_i\prod_{j<i,\ ij\in E}Z_j$$
--
--   on $m$ qubits; it depends on the vertex order.
--
--   The module also fixes the operator norm $\|\cdot\|$, the Gibbs state $\rho_\beta=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$, the natural-logarithm von Neumann entropy, partial traces and the mutual information $I(A:B)=S(\rho_A)+S(\rho_B)-S(\rho)$, the partial transpose on a set of qubits and the NPT property (partial transpose not positive semidefinite), density matrices, the trace distance $D_{\rm tr}(\rho,\sigma)=\tfrac12\operatorname{Tr}|\rho-\sigma|$, the vector $|M\rangle=(M\otimes I)\Psi_{\rm ME}$, and operators supported on a set of sites.
--
--   **Formalization Note** Paulis are labelled $0,1,2,3$ for $I,X,Y,Z$. The locality of a Pauli string is the number of qubits on which it acts nontrivially.
-- source:
--   Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Eqs. (1)-(3), pp. 1-2; Section V, pp. 17-20; Theorem 1, p. 4

import Mathlib

open Matrix
open scoped Kronecker ComplexOrder

namespace RedundancyFreeHam

/-!
# Operators, Pauli strings and redundancy-free Hamiltonians

Hastings–Schmidhuber, *On The Complexity of Redundancy-Free Quantum Hamiltonians*,
arXiv:2610.03697v1, Eqs. (1)–(3), pp. 1–2; Section V, pp. 17–20; Theorem 1, p. 4.

* A system of qubits indexed by a finite type `Q` has computational basis `Q → Fin 2`
  (`QBasis Q`); operators are complex matrices on that basis.
* `pauli1 0 = I`, `pauli1 1 = X`, `pauli1 2 = Y`, `pauli1 3 = Z`; a Pauli string `P : Q → Fin 4`
  is the Hermitian tensor product `⊗_q σ_{P q}` (`pauliString`).
* Two Pauli strings anticommute iff their symplectic product is `1` mod 2 (`Anticommute`).
* A family `O : ι → Matrix κ κ ℂ` is **redundancy-free** (Eq. (1)) if the trace of every product
  of family members in which some member occurs an odd number of times vanishes
  (`IsRedundancyFree`). A family of Pauli strings is **Pauli redundancy-free** if no nonempty
  product of distinct members is a scalar multiple of the identity (`PauliRedundancyFree`),
  i.e. the X/Z labels of every nonempty subfamily do not sum to zero.
* The **canonical realization** (Eq. (2)) of a graph `G` on `Fin m` is
  `O_i = X_i ∏_{j < i, ij ∈ E} Z_j` on `m` qubits (`canonicalString`); it depends on the vertex
  order, which is the order of `Fin m`.
* Norms are operator (spectral) norms (`opNorm`). Gibbs states are `e^{−βH}/Tr e^{−βH}`, entropies
  are natural-log von Neumann entropies, partial transposes, trace distances and the vector
  `|Q⟩ = (Q ⊗ I)Ψ_ME` of Section II are defined below.
-/

/-- Computational basis of a system of qubits indexed by `Q`. -/
abbrev QBasis (Q : Type*) := Q → Fin 2

/-- The single-qubit Paulis: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Hermitian Pauli string `⊗_q σ_{P q}` on the qubits `Q`. -/
def pauliString {Q : Type*} [Fintype Q] (P : Q → Fin 4) : Matrix (QBasis Q) (QBasis Q) ℂ :=
  fun s t => ∏ q, pauli1 (P q) (s q) (t q)

/-- X-exponent of a single-qubit Pauli (`X, Y ↦ 1`). -/
def xBit : Fin 4 → Fin 2 := ![0, 1, 1, 0]

/-- Z-exponent of a single-qubit Pauli (`Y, Z ↦ 1`). -/
def zBit : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- The single-qubit Pauli (up to phase) with X-exponent `x` and Z-exponent `z`:
`(0,0) ↦ I`, `(1,0) ↦ X`, `(1,1) ↦ Y`, `(0,1) ↦ Z`. -/
def letterOf (x z : Fin 2) : Fin 4 :=
  if x = 0 then (if z = 0 then 0 else 3) else (if z = 0 then 1 else 2)

/-- Two Pauli strings anticommute: their symplectic product is `1` mod 2. -/
def Anticommute {Q : Type*} [Fintype Q] (P P' : Q → Fin 4) : Prop :=
  (∑ q, (xBit (P q) * zBit (P' q) + zBit (P q) * xBit (P' q))) = 1

instance {Q : Type*} [Fintype Q] (P P' : Q → Fin 4) : Decidable (Anticommute P P') := by
  unfold Anticommute; infer_instance

/-- Number of members of the family `T` (other than `i`) that anticommute with `T i`. -/
def acNeighbors {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] (T : ι → Q → Fin 4)
    (i : ι) : ℕ :=
  (Finset.univ.filter (fun j => j ≠ i ∧ Anticommute (T i) (T j))).card

/-- The (maximum) degree of the anticommutation graph of the family `T`. -/
def acDegree {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] (T : ι → Q → Fin 4) : ℕ :=
  Finset.univ.sup (acNeighbors T)

/-- The anticommutation graph of a family of Pauli strings: an edge `ij` iff `i ≠ j` and
`T i`, `T j` anticommute (the symplectic product is symmetric, so `fromRel` adds nothing). -/
def acGraph {ι Q : Type*} [Fintype Q] (T : ι → Q → Fin 4) : SimpleGraph ι :=
  SimpleGraph.fromRel (fun i j => Anticommute (T i) (T j))

instance {ι Q : Type*} [DecidableEq ι] [Fintype Q] (T : ι → Q → Fin 4) :
    DecidableRel (acGraph T).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (Anticommute (T i) (T j) ∨ Anticommute (T j) (T i))))

/-- Number of qubits on which a Pauli string acts nontrivially (its locality). -/
def weight {Q : Type*} [Fintype Q] (P : Q → Fin 4) : ℕ :=
  (Finset.univ.filter (fun q => P q ≠ 0)).card

/-- **Pauli redundancy-free** (p. 1): no nonempty product of distinct members of the family is a
scalar multiple of the identity, i.e. for every nonempty subfamily `S` the X- or Z-labels of
`S` do not sum to zero on some qubit. -/
def PauliRedundancyFree {ι Q : Type*} [Fintype Q] (T : ι → Q → Fin 4) : Prop :=
  ∀ S : Finset ι, S.Nonempty →
    ∃ q, (∑ i ∈ S, xBit (T i q)) ≠ 0 ∨ (∑ i ∈ S, zBit (T i q)) ≠ 0

/-- The ordered product `O_{w₁} O_{w₂} ⋯ O_{w_k}` of the family along a word `w`. -/
def wordProd {ι κ : Type*} [Fintype κ] [DecidableEq κ] (O : ι → Matrix κ κ ℂ) (w : List ι) :
    Matrix κ κ ℂ :=
  (w.map O).prod

/-- **Redundancy-free** (Eq. (1), p. 1): the trace vanishes for every product of family members
in which some member appears an odd number of times. -/
def IsRedundancyFree {ι κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (O : ι → Matrix κ κ ℂ) : Prop :=
  ∀ w : List ι, (∃ i, Odd (w.count i)) → (wordProd O w).trace = 0

/-- The Hamiltonian `H = Σ_i J_i O_i`. -/
def hamiltonian {ι κ : Type*} [Fintype ι] (J : ι → ℝ) (O : ι → Matrix κ κ ℂ) :
    Matrix κ κ ℂ :=
  ∑ i, (J i : ℂ) • O i

/-- Operator (spectral) norm of a square matrix. -/
noncomputable def opNorm {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) : ℝ :=
  ‖(Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)) M‖

/-- Gibbs state `ρ_β = e^{−βH}/Tr e^{−βH}`. -/
noncomputable def gibbsState {κ : Type*} [Fintype κ] [DecidableEq κ] (β : ℝ)
    (H : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (NormedSpace.exp (-(β : ℂ) • H)).trace⁻¹ • NormedSpace.exp (-(β : ℂ) • H)

/-- Natural-log von Neumann entropy `S(ρ) = −Tr ρ log ρ` (functional calculus of `x log x`,
with `0 log 0 = 0`). -/
noncomputable def entropy {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ : Matrix κ κ ℂ) : ℝ :=
  -(cfc (fun x : ℝ => x * Real.log x) ρ).trace.re

/-- Partial trace over the second factor, `Tr_B`. -/
def traceB {α β : Type*} [Fintype β] (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun a a' => ∑ b, M (a, b) (a', b)

/-- Partial trace over the first factor, `Tr_A`. -/
def traceA {α β : Type*} [Fintype α] (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun b b' => ∑ a, M (a, b) (a, b')

/-- Mutual information `I(A:B) = S(ρ_A) + S(ρ_B) − S(ρ)` of a state on `A ⊗ B`. -/
noncomputable def mutualInfo {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  entropy (traceB ρ) + entropy (traceA ρ) - entropy ρ

/-- Partial transpose on the qubits of `T`: the basis values on `T` are exchanged between the
row and column index. -/
def ptranspose {Q : Type*} [DecidableEq Q] (T : Finset Q) (M : Matrix (QBasis Q) (QBasis Q) ℂ) :
    Matrix (QBasis Q) (QBasis Q) ℂ :=
  fun s t => M (fun q => if q ∈ T then t q else s q) (fun q => if q ∈ T then s q else t q)

/-- A state is **NPT** across `T | Tᶜ` when its partial transpose on `T` is not positive
semidefinite (for a Hermitian state: has a negative eigenvalue). -/
def IsNPT {Q : Type*} [Fintype Q] [DecidableEq Q] (T : Finset Q)
    (ρ : Matrix (QBasis Q) (QBasis Q) ℂ) : Prop :=
  ¬ (ptranspose T ρ).PosSemidef

/-- Density matrix: positive semidefinite with unit trace. -/
def IsDensity {κ : Type*} [Fintype κ] (ρ : Matrix κ κ ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Trace distance `D_tr(ρ, σ) = ½ Tr |ρ − σ|`. -/
noncomputable def traceDist {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ σ : Matrix κ κ ℂ) : ℝ :=
  (1 / 2 : ℝ) * (cfc (fun x : ℝ => |x|) (ρ - σ)).trace.re

/-- The vector `|M⟩ = (M ⊗ I) Ψ_ME`, `Ψ_ME = |κ|^{−1/2} Σ_z |z⟩_L |z⟩_R`; its `(x, y)` entry is
`|κ|^{−1/2} M x y`. -/
noncomputable def ketOp {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) : κ × κ → ℂ :=
  fun p => ((Real.sqrt (Fintype.card κ) : ℝ) : ℂ)⁻¹ * M p.1 p.2

/-- The rank-one operator `|v⟩⟨v|`. -/
def proj {κ : Type*} (v : κ → ℂ) : Matrix κ κ ℂ := vecMulVec v (star v)

/-- Canonical redundancy-free realization (Eq. (2)): `O_i = X_i ∏_{j < i, ij ∈ E} Z_j` on the
qubits `Fin m` (vertex order = order of `Fin m`). -/
def canonicalString {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (i : Fin m) :
    Fin m → Fin 4 :=
  fun q => if q = i then 1 else if q < i ∧ G.Adj i q then 3 else 0

open Classical in
/-- An operator on `V → X` is **supported on** `S` if it acts as the identity outside `S`:
`M = M_S ⊗ I_{Sᶜ}`. -/
def IsSupportedOn {V X : Type*} (S : Set V) (M : Matrix (V → X) (V → X) ℂ) : Prop :=
  ∃ f : (S → X) → (S → X) → ℂ, ∀ s t,
    M s t = if (∀ v, v ∉ S → s v = t v) then f (fun v => s v) (fun v => t v) else 0

end RedundancyFreeHam


