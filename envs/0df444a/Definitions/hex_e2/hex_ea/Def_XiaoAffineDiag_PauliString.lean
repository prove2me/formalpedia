-- Prove2me | Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
-- name    : XiaoAffineDiag_PauliString
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:08.143547+00:00
-- url     : https://prove2.me/theorems/e2ea1cbb-def2-5470-8795-e0c4033216e8
-- title:
--   Qubits, Pauli strings, the Pauli group $\mathcal P_n$, stabilizer tableaux and syndrome projectors
-- statement:
--   Operators on $n$ qubits are complex $2^n\times2^n$ matrices indexed by computational-basis bit strings $y\in\mathbb Z_2^n$. With $X(x)|y\rangle=|y+x\rangle$ and $Z(z)|y\rangle=(-1)^{z\cdot y}|y\rangle$, a **Pauli string** is $i^kX(x)Z(z)$ with $k\in\mathbb Z_4$, $x,z\in\mathbb Z_2^n$, and the **Pauli group** is $\mathcal P_n=\{\pm1,\pm i\}\cdot\{I,X,Y,Z\}^{\otimes n}$, the set of these matrices (Section S1.1). $\{e^{i\phi}\}\cdot\mathcal P_n$ allows every global phase. The binary commutator $\langle A,B\rangle\in\{0,1\}$ is $0$ iff $A$ and $B$ commute.
--
--   A **stabilizer tableau** of a pure $n$-qubit stabilizer state is a list of $n$ Hermitian, pairwise commuting Pauli strings whose binary vectors $(x,z)$ are linearly independent over $\mathbb F_2$; $|\Omega\rangle$ is a unit vector fixed by all of them (unique up to a global phase). For commuting Hermitian Pauli checks $M_1,\dots,M_m$ the paper writes $M^{(\mathbf r)}=\prod_iM_i^{r_i}$ ($\mathbf r\in\mathbb Z_2^m$) and the syndrome projector $\Pi_{\mathbf s}=\prod_i\big(I+(-1)^{s_i}M_i\big)/2$: outcome $(-1)^{s_i}$ of $M_i$ is the syndrome bit $s_i$. Finally $\langle v|A|v\rangle=\operatorname{Tr}(A\,|v\rangle\langle v|)$.
--
--   **Formalization Note** Basis strings are `Fin n → ZMod 2`; products over checks are taken in increasing index order (the checks commute, so the order does not matter). The Pauli group is a set of elements of the unitary group. The tableau and the state are separate data: the algorithms read the tableau, the statements use the vector.
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Section S1.1, SM p. 2 (PDF p. 9); Theorem 3 and Eq. (5), p. 3

import Mathlib

/-!
# Qubits, Pauli strings, the Pauli group, stabilizer tableaux and syndrome projectors

Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, *Efficient fidelity simulation of
high-rate magic distillation circuits*, arXiv:2610.03605v1, Section S1.1, SM p. 2 (PDF p. 9);
Theorem 3 and Eq. (5), p. 3.

* `n` qubits are indexed by `Fin n`; a computational-basis state is a bit string
  `x : Fin n → ZMod 2`; an operator is a complex matrix indexed by bit strings.
* A **Pauli string** is `(k, x, z)` with `k : ZMod 4`, `x z : Fin n → ZMod 2`; its matrix is
  `i^k X(x) Z(z)` with `X(x)|y⟩ = |y + x⟩` and `Z(z)|y⟩ = (−1)^{z·y}|y⟩`. The **Pauli group**
  `P_n = {±1, ±i}·{I, X, Y, Z}^{⊗n}` is the set of these matrices (as unitaries); `{e^{iϕ}}·P_n` is
  the first level of the Clifford hierarchy.
* A **stabilizer tableau** of a pure state: `n` Hermitian, pairwise commuting Pauli strings with
  linearly independent binary vectors `(x, z)`; `Ω` is a unit vector fixed by all of them.
* For commuting Hermitian Pauli checks `M_1, …, M_m`: `M^(r) = ∏_i M_i^{r_i}` (product in index
  order) and the syndrome projector `Π_s = ∏_i (I + (−1)^{s_i} M_i)/2` (outcome `(−1)^{s_i}`).
* `expect A v = ⟨v|A|v⟩`, the Born-rule value `Tr(A |v⟩⟨v|)`.
-/

open Matrix

namespace XiaoAffineDiag

/-- Computational-basis labels of `n` qubits: bit strings. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- Operators on `n` qubits: complex matrices indexed by bit strings. -/
abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

/-- State vectors of `n` qubits. -/
abbrev Vec (n : ℕ) := Bits n → ℂ

/-- The unitary group on `n` qubits. -/
abbrev UG (n : ℕ) := Matrix.unitaryGroup (Bits n) ℂ

/-- `(−1)^b` for a bit `b`. -/
def signOf (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- `X(x)`: the X-type Pauli string `|y⟩ ↦ |y + x⟩`. -/
def xMat {n : ℕ} (x : Bits n) : Op n :=
  fun u v => if u = v + x then 1 else 0

/-- `Z(z)`: the Z-type Pauli string `|y⟩ ↦ (−1)^{z·y}|y⟩`. -/
def zMat {n : ℕ} (z : Bits n) : Op n :=
  Matrix.diagonal fun y => signOf (z ⬝ᵥ y)

/-- A Pauli string `i^phase X(x) Z(z)`. -/
structure PauliString (n : ℕ) where
  phase : ZMod 4
  x : Bits n
  z : Bits n
  deriving DecidableEq

instance (n : ℕ) : Fintype (PauliString n) :=
  Fintype.ofEquiv (ZMod 4 × Bits n × Bits n)
    ⟨fun t => ⟨t.1, t.2.1, t.2.2⟩, fun p => (p.phase, p.x, p.z), fun _ => rfl, fun _ => rfl⟩

/-- The matrix `i^k X(x) Z(z)` of a Pauli string. -/
noncomputable def pauliMat {n : ℕ} (p : PauliString n) : Op n :=
  (Complex.I ^ p.phase.val) • (xMat p.x * zMat p.z)

/-- The Pauli group `P_n = {±1, ±i}·{I,X,Y,Z}^{⊗n}` as a set of unitaries. -/
def pauliGroup (n : ℕ) : Set (UG n) :=
  {U | ∃ p : PauliString n, (U : Op n) = pauliMat p}

/-- Global phases `{e^{iϕ} I}`. -/
def globalPhases (n : ℕ) : Set (UG n) :=
  {U | ∃ ϕ : ℝ, (U : Op n) = Complex.exp (ϕ * Complex.I) • (1 : Op n)}

/-- `C^{(1)}_n = {e^{iϕ}}·P_n`: Pauli operators with an arbitrary global phase. -/
def phasePauli (n : ℕ) : Set (UG n) :=
  {U | ∃ (ϕ : ℝ) (p : PauliString n), (U : Op n) = Complex.exp (ϕ * Complex.I) • pauliMat p}

/-- The binary symplectic vector `(x, z)` of a Pauli string. -/
def PauliString.symp {n : ℕ} (p : PauliString n) : Fin n ⊕ Fin n → ZMod 2 :=
  Sum.elim p.x p.z

/-- A Hermitian Pauli string (an observable with eigenvalues `±1`). -/
def PauliString.IsHerm {n : ℕ} (p : PauliString n) : Prop :=
  (pauliMat p).IsHermitian

/-- Pauli strings `p`, `q` commute. -/
def PauliString.Commutes {n : ℕ} (p q : PauliString n) : Prop :=
  pauliMat p * pauliMat q = pauliMat q * pauliMat p

/-- The binary commutator `⟨A, B⟩ ∈ {0,1}` of two operators that commute or anticommute: `0` iff
they commute (S1.1); used for the matrix `B_ij = ⟨K_i, S_j⟩` of Algorithm 1. -/
noncomputable def binComm {n : ℕ} (A B : Op n) : ZMod 2 :=
  by classical exact if A * B = B * A then 0 else 1

/-- A list of commuting Hermitian Pauli checks. -/
def IsCommutingHermitian {n m : ℕ} (M : Fin m → PauliString n) : Prop :=
  (∀ i, (M i).IsHerm) ∧ ∀ i j, (M i).Commutes (M j)

/-- A stabilizer tableau of a pure `n`-qubit stabilizer state: `n` Hermitian, pairwise commuting
Pauli strings whose binary vectors are linearly independent over `𝔽₂`. -/
def IsStabTableau {n : ℕ} (S : Fin n → PauliString n) : Prop :=
  IsCommutingHermitian S ∧ LinearIndependent (ZMod 2) (fun j => (S j).symp)

/-- `Ω` is a unit vector stabilized by the tableau `S` (so `|Ω⟩` is the stabilizer state of `S`,
unique up to a global phase). -/
def IsStabState {n : ℕ} (S : Fin n → PauliString n) (Ω : Vec n) : Prop :=
  IsStabTableau S ∧ star Ω ⬝ᵥ Ω = 1 ∧ ∀ j, pauliMat (S j) *ᵥ Ω = Ω

/-- `M^(r) = ∏_i M_i^{r_i}`, product in increasing index order. -/
noncomputable def checkProd {n m : ℕ} (M : Fin m → PauliString n) (r : Fin m → ZMod 2) : Op n :=
  (List.ofFn fun i => if r i = 0 then (1 : Op n) else pauliMat (M i)).prod

/-- The syndrome projector `Π_s = ∏_i (I + (−1)^{s_i} M_i)/2` (outcome of `M_i` is `(−1)^{s_i}`). -/
noncomputable def syndProj {n m : ℕ} (M : Fin m → PauliString n) (s : Fin m → ZMod 2) : Op n :=
  (List.ofFn fun i => ((1 : ℂ) / 2) • ((1 : Op n) + signOf (s i) • pauliMat (M i))).prod

/-- `⟨v|A|v⟩ = Tr(A |v⟩⟨v|)`. -/
noncomputable def expect {n : ℕ} (A : Op n) (v : Vec n) : ℂ :=
  star v ⬝ᵥ (A *ᵥ v)

/-- `⟨u|A|v⟩`. -/
noncomputable def braket {n : ℕ} (u : Vec n) (A : Op n) (v : Vec n) : ℂ :=
  star u ⬝ᵥ (A *ᵥ v)

end XiaoAffineDiag


