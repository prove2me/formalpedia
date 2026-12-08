-- Prove2me | Definitions.hex_0f.hex_b0.Def_EPRPhase_Pauli
-- name    : EPRPhase_Pauli
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:42.083363+00:00
-- url     : https://prove2.me/theorems/0fb01fe5-ac75-50ab-a75f-470849aaf8c7
-- title:
--   Paulis, Bell states, the Bell form $K(\alpha,\beta,\gamma)$ of Eq. (1), $J(s)$, $K^b_{\mathrm{EPR}}$ of Eq. (2), the Pauli form $aXX+bYY+cZZ$, and placement of local terms
-- statement:
--   Basis states of $k$ qubits are bit strings $s:\{0,\dots,k-1\}\to\{0,1\}$; qubit $0$ of a two-qubit term is the first tensor factor.
--   - $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix}$, $Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$; $A\otimes B$ on two qubits.
--   - Bell states $|\psi^\pm\rangle=(|01\rangle\pm|10\rangle)/\sqrt2$, $|\phi^\pm\rangle=(|00\rangle\pm|11\rangle)/\sqrt2$; $|v\rangle\langle v|$ the rank-one projector.
--   - Eq. (1): $K(\alpha,\beta,\gamma)=\alpha|\psi^+\rangle\langle\psi^+|+\beta|\phi^+\rangle\langle\phi^+|+\gamma|\phi^-\rangle\langle\phi^-|$ (singlet energy $0$; the ordering $\alpha\ge\beta\ge\gamma$ is a hypothesis where used).
--   - Pauli form $aXX+bYY+cZZ$.
--   - $J(s)=-s|\psi^-\rangle\langle\psi^-|-|\psi^+\rangle\langle\psi^+|$ (p. 2).
--   - Eq. (2): $K^b_{\mathrm{EPR}}=(b+1)|\psi^+\rangle\langle\psi^+|+(b-1)|\phi^-\rangle\langle\phi^-|=K(b+1,0,b-1)$.
--   - A local term is a pair (locality $k$, a $2^k\times2^k$ matrix), so a term set may mix localities ($\{XX,Y\}$). $h$ placed on the ordered tuple $q$ of qubits of an $n$-qubit register acts as $h$ on qubits $q_0,\dots,q_{k-1}$ and as the identity elsewhere; $A_u$ and $h_{u,v}$ are the single-qubit and two-qubit placements.
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, p. 2 (Bell states, J(s)), p. 4 (Eqs. (1), (2)), p. 11 (§2.3), p. 24 (Eqs. (9)–(10))

import Mathlib

/-!
# Qubits, Paulis, Bell states and the symmetric 2-local terms

Marwaha and Sud, *A complexity phase transition at the EPR Hamiltonian*, arXiv:2604.13026v1:
the Bell states and `J(s)` (p. 2), the Bell form `K(α, β, γ)` of Eq. (1) (p. 4), `K^b_EPR` of
Eq. (2) (p. 4), the Pauli form `aXX + bYY + cZZ` (p. 11, §2.3; Eqs. (9)–(10), p. 24), and the
placement of a `k`-local term on an ordered tuple of qubits (p. 2, §1.1).

Conventions.
* A basis state of `k` qubits is `s : Fin k → Fin 2`; qubit `0` of a two-qubit term is the first
  tensor factor, so `|01⟩` is `s 0 = 0, s 1 = 1`.
* `X = [[0,1],[1,0]]`, `Y = [[0,−i],[i,0]]`, `Z = [[1,0],[0,−1]]` in the basis `|0⟩, |1⟩`.
* `|ψ±⟩ = (|01⟩ ± |10⟩)/√2`, `|ϕ±⟩ = (|00⟩ ± |11⟩)/√2` (p. 2); the singlet is `|ψ−⟩`.
* A local term is a pair `(k, h)` of a locality `k` and a `2^k × 2^k` matrix `h`, so a term set
  may mix localities (the set `{XX, Y}` of Lemma 10 has a 2-local and a 1-local term).
* `placeOp h q` acts as `h` on the qubits `q 0, …, q (k−1)` (in this order) of an `n`-qubit
  register and as the identity on the others. It is meant for pairwise distinct `q j < n`; the
  validity predicates of the instances require exactly that.
-/

noncomputable section

open Matrix

namespace EPRPhase

/-- Pauli `X`. -/
def pX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Y = [[0, −i], [i, 0]]`. -/
def pY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `Z`. -/
def pZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- A single-qubit operator as a matrix on `Fin 1 → Fin 2`. -/
def oneQubit (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
  fun s t => A (s 0) (t 0)

/-- The two-qubit product `A ⊗ B` (`A` on qubit `0`, `B` on qubit `1`). -/
def pp (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  fun s t => A (s 0) (t 0) * B (s 1) (t 1)

/-- The two-qubit basis vector `|ij⟩`. -/
def ket2 (i j : Fin 2) : (Fin 2 → Fin 2) → ℂ := fun s => if s 0 = i ∧ s 1 = j then 1 else 0

/-- `1/√2` as a complex number. -/
def invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- `|ψ+⟩ = (|01⟩ + |10⟩)/√2`. -/
def psiPlus : (Fin 2 → Fin 2) → ℂ := invSqrt2 • (ket2 0 1 + ket2 1 0)

/-- `|ψ−⟩ = (|01⟩ − |10⟩)/√2`, the singlet. -/
def psiMinus : (Fin 2 → Fin 2) → ℂ := invSqrt2 • (ket2 0 1 - ket2 1 0)

/-- `|ϕ+⟩ = (|00⟩ + |11⟩)/√2`. -/
def phiPlus : (Fin 2 → Fin 2) → ℂ := invSqrt2 • (ket2 0 0 + ket2 1 1)

/-- `|ϕ−⟩ = (|00⟩ − |11⟩)/√2`. -/
def phiMinus : (Fin 2 → Fin 2) → ℂ := invSqrt2 • (ket2 0 0 - ket2 1 1)

/-- The rank-one projector `|v⟩⟨v|`. -/
def proj {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ := vecMulVec v (star v)

/-- The Bell form of Eq. (1), p. 4: `K(α, β, γ) = α|ψ+⟩⟨ψ+| + β|ϕ+⟩⟨ϕ+| + γ|ϕ−⟩⟨ϕ−|`
(the singlet `|ψ−⟩` has energy `0`). The ordering `α ≥ β ≥ γ` is a hypothesis of the theorems. -/
def bellTerm (α β γ : ℝ) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  (α : ℂ) • proj psiPlus + (β : ℂ) • proj phiPlus + (γ : ℂ) • proj phiMinus

/-- The Pauli form `aXX + bYY + cZZ` (§2.3, p. 11). -/
def pauliTerm (a b c : ℝ) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  (a : ℂ) • pp pX pX + (b : ℂ) • pp pY pY + (c : ℂ) • pp pZ pZ

/-- The toy-model term `J(s) = −s|ψ−⟩⟨ψ−| − |ψ+⟩⟨ψ+|` (p. 2). -/
def toyTerm (s : ℝ) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  (-(s : ℂ)) • proj psiMinus - proj psiPlus

/-- `K^b_EPR = (b + 1)|ψ+⟩⟨ψ+| + (b − 1)|ϕ−⟩⟨ϕ−|` (Eq. (2), p. 4), i.e. `K(b + 1, 0, b − 1)`.
The range `−1 ≤ b ≤ 1` is a hypothesis where it is used. -/
def eprStarTerm (b : ℝ) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  bellTerm (b + 1) 0 (b - 1)

/-- A local term: a locality `k` and a `2^k × 2^k` matrix on `Fin k → Fin 2`. -/
abbrev LocalTerm := Σ k : ℕ, Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ

/-- A 2-local term. -/
def twoLocal (h : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) : LocalTerm := ⟨2, h⟩

/-- A 1-local term. -/
def oneLocal (A : Matrix (Fin 2) (Fin 2) ℂ) : LocalTerm := ⟨1, oneQubit A⟩

/-- The bit of a basis state at index `i` (`0` out of range). -/
def bitOf {n : ℕ} (s : Fin n → Fin 2) (i : ℕ) : Fin 2 :=
  if h : i < n then s ⟨i, h⟩ else 0

/-- `h ⊗ I`: the `k`-local matrix `h` acting on the qubits `q 0, …, q (k − 1)` (in this order) of an
`n`-qubit register and as the identity on every other qubit. -/
def placeOp {n k : ℕ} (h : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) (q : Fin k → ℕ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun s t =>
    if ∀ i : Fin n, (∀ j, q j ≠ i.val) → s i = t i then
      h (fun j => bitOf s (q j)) (fun j => bitOf t (q j))
    else 0

/-- A single-qubit operator `A` on qubit `u` of an `n`-qubit register (`A_u`). -/
def onQubit {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  placeOp (oneQubit A) (fun _ => u.val)

/-- A two-qubit term `h` on the ordered pair `(u, v)` of an `n`-qubit register (`h_{u,v}`). -/
def onPair {n : ℕ} (h : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (u v : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  placeOp h ![u.val, v.val]

end EPRPhase


