-- Prove2me | Definitions.hex_fa.hex_16.Def_CityQOTP
-- name    : CityQOTP
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:29:38.598648+00:00
-- url     : https://prove2.me/theorems/fa16cb10-a540-5e09-a99e-f2ec14392ca2
-- title:
--   Private quantum channels and the quantum one-time pad
-- statement:
--   All spaces are finite-dimensional. For a finite set $X$ write $\mathbb{C}^X$ for the Hilbert space with orthonormal basis $\{|x\rangle\}_{x\in X}$; operators on $\mathbb{C}^X$ are $X\times X$ complex matrices, and $\mathbb{C}^{A\times R}=\mathbb{C}^A\otimes\mathbb{C}^R$. A **state** on $\mathbb{C}^X$ is an operator $\rho\ge 0$ with $\operatorname{tr}\rho=1$.
--
--   - **Pauli operators.** For $a,b\in\{0,1\}^n$, the operator $X^aZ^b$ on $n$ qubits $\mathbb{C}^{\{0,1\}^n}$ is
--
--     $$X^aZ^b\,|y\rangle := (-1)^{b\cdot y}\,|y\oplus a\rangle ,\qquad b\cdot y=\sum_i b_iy_i ,$$
--
--     i.e. $\langle x|X^aZ^b|y\rangle=(-1)^{b\cdot y}\,[x=y\oplus a]$. For $n=0$ it is the $1\times1$ identity.
--   - **Tensor products and partial trace.** For operators $L$ on $\mathbb{C}^A$ and $N$ on $\mathbb{C}^R$, $L\otimes N$ has entries $\langle a,r|L\otimes N|a',r'\rangle=L_{aa'}N_{rr'}$. For an operator $M$ on $\mathbb{C}^A\otimes\mathbb{C}^R$,
--
--     $$\langle r|\operatorname{tr}_A M|r'\rangle := \sum_{a\in A}\langle a,r|M|a,r'\rangle .$$
--
--   - **Private quantum channel.** A channel $P=(K,p,U)$ on a finite register $A$ consists of a finite key set $K$, weights $p:K\to\mathbb{R}$ and an operator $U_k$ on $\mathbb{C}^A$ for each $k\in K$. It is **valid** if $p_k\ge 0$, $\sum_k p_k=1$ and every $U_k$ is unitary. Its averaged encryption maps are
--
--     $$\mathcal{E}_P(M) := \sum_{k\in K}p_k\,U_kMU_k^\dagger ,\qquad \mathcal{E}_P^{R}(M) := \sum_{k\in K}p_k\,(U_k\otimes 1_R)\,M\,(U_k\otimes 1_R)^\dagger ,$$
--
--     for operators $M$ on $\mathbb{C}^A$ and on $\mathbb{C}^A\otimes\mathbb{C}^R$ respectively. $P$ is **perfectly private with output $\rho_0$** if $\mathcal{E}_P(\rho)=\rho_0$ for every state $\rho$ on $\mathbb{C}^A$.
--   - **Quantum one-time pad.** $\mathrm{QOTP}_n$ is the channel on $A=\{0,1\}^n$ with $K=\{0,1\}^n\times\{0,1\}^n$, $p_{(a,b)}=4^{-n}$ and $U_{(a,b)}=X^aZ^b$.
-- source:
--   Ambainis–Mosca–Tapp–de Wolf, Private quantum channels, FOCS 2000, https://arxiv.org/abs/quant-ph/0003101, Definition 3.1; Boykin–Roychowdhury, Optimal encryption of quantum bits, https://arxiv.org/abs/quant-ph/0003059

import Mathlib

/-!
# Private quantum channels and the quantum one-time pad

Finite-dimensional model. Every register is a finite type `X`; an operator is a
`Matrix X X ℂ`; a pair of registers is the product type, so `A × R` is the tensor product
`A ⊗ R`. `n` qubits live on `Fin n → Bool` (`false = 0`, `true = 1`).

Sources: Ambainis–Mosca–Tapp–de Wolf, *Private quantum channels*, FOCS 2000,
arXiv:quant-ph/0003101 (AMTW00); Boykin–Roychowdhury, *Optimal encryption of quantum bits*,
arXiv:quant-ph/0003059 (BR00).

* `pauli a b = X^a Z^b` is the `n`-qubit Pauli operator `|y⟩ ↦ (−1)^{b·y} |y ⊕ a⟩`.
* `tens L N = L ⊗ N`, `tensL U = U ⊗ 1` and `ptrA M = tr_A M` for operators on `A ⊗ R`.
* A **private quantum channel** (without ancilla; AMTW00 Definition 3.1 with `S` the set of all
  pure states, equivalently by linearity all density matrices, and `m = n`, generalised from
  `2^n` to an arbitrary finite dimension `|A|`) on a register `A` is a finite key set `K`, a probability distribution `p`
  on `K` and a unitary `U k` on `A` for every key `k`. Encryption of `ρ` under key `k` is
  `U k ρ (U k)†`; `PQC.enc M = ∑ₖ pₖ Uₖ M Uₖ†` is what an eavesdropper without the key sees.
  The channel is **perfectly private with output `ρ₀`** if `enc ρ = ρ₀` for every density
  matrix `ρ` on `A`.
* `PQC.encL R M = ∑ₖ pₖ (Uₖ ⊗ 1) M (Uₖ ⊗ 1)†` is the encryption of the `A`-part of an operator
  on `A ⊗ R` (`R` a side-information register).
* `qotp n` is the quantum one-time pad: the key is `(a, b) ∈ {0,1}^n × {0,1}^n`, uniform, and
  `U (a, b) = X^a Z^b`.
-/

namespace CityQOTP

open scoped BigOperators Matrix ComplexOrder

/-- A density matrix: positive semidefinite with trace `1`. -/
def IsState {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-! ## Pauli operators -/

/-- The `n`-qubit Pauli operator `X^a Z^b`: `X^a Z^b |y⟩ = (−1)^{b·y} |y ⊕ a⟩`, i.e. the entry
at `(x, y)` is `(−1)^{b·y}` if `x = y ⊕ a` and `0` otherwise. -/
def pauli {n : ℕ} (a b : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun x y => if (∀ i, x i = xor (y i) (a i)) then ∏ i, (if b i && y i then (-1 : ℂ) else 1)
    else 0

/-! ## Tensor products and the partial trace -/

/-- The tensor product `L ⊗ N` of an operator on `A` and an operator on `R`. -/
def tens {A R : Type*} (L : Matrix A A ℂ) (N : Matrix R R ℂ) : Matrix (A × R) (A × R) ℂ :=
  fun p q => L p.1 q.1 * N p.2 q.2

/-- `U ⊗ 1` on `A ⊗ R`. -/
def tensL {A R : Type*} [DecidableEq R] (U : Matrix A A ℂ) : Matrix (A × R) (A × R) ℂ :=
  fun p q => if p.2 = q.2 then U p.1 q.1 else 0

/-- The partial trace over the first register: `(tr_A M) r r' = ∑ₐ M (a, r) (a, r')`. -/
def ptrA {A R : Type*} [Fintype A] (M : Matrix (A × R) (A × R) ℂ) : Matrix R R ℂ :=
  fun r r' => ∑ a, M (a, r) (a, r')

/-! ## Private quantum channels -/

/-- A private quantum channel on the register `A` (syntax only): a finite key set `K`, weights
`p` and an operator `U k` for every key. -/
structure PQC (A : Type) where
  K : Type
  [fintypeK : Fintype K]
  p : K → ℝ
  U : K → Matrix A A ℂ

attribute [instance] PQC.fintypeK

/-- `p` is a probability distribution and every `U k` is unitary. -/
def PQC.IsValid {A : Type} [Fintype A] [DecidableEq A] (P : PQC A) : Prop :=
  (∀ k, 0 ≤ P.p k) ∧ ∑ k, P.p k = 1 ∧ ∀ k, (P.U k)ᴴ * P.U k = 1

/-- The encryption map averaged over the key: `M ↦ ∑ₖ pₖ Uₖ M Uₖ†`. -/
noncomputable def PQC.enc {A : Type} [Fintype A] (P : PQC A) (M : Matrix A A ℂ) :
    Matrix A A ℂ :=
  ∑ k, (P.p k : ℂ) • (P.U k * M * (P.U k)ᴴ)

/-- The encryption map applied to the `A`-part of an operator on `A ⊗ R`:
`M ↦ ∑ₖ pₖ (Uₖ ⊗ 1) M (Uₖ ⊗ 1)†`. -/
noncomputable def PQC.encL {A : Type} [Fintype A] (P : PQC A) (R : Type) [Fintype R]
    [DecidableEq R] (M : Matrix (A × R) (A × R) ℂ) : Matrix (A × R) (A × R) ℂ :=
  ∑ k, (P.p k : ℂ) • (tensL (P.U k) * M * (tensL (P.U k))ᴴ)

/-- Perfect privacy with output `ρ₀`: every density matrix on `A` is encrypted to `ρ₀`. -/
def PQC.IsPrivate {A : Type} [Fintype A] (P : PQC A) (ρ₀ : Matrix A A ℂ) : Prop :=
  ∀ ρ : Matrix A A ℂ, IsState ρ → P.enc ρ = ρ₀

/-- The quantum one-time pad on `n` qubits: uniform key `(a, b) ∈ {0,1}^n × {0,1}^n` (`2n`
bits), `U (a, b) = X^a Z^b`. -/
noncomputable def qotp (n : ℕ) : PQC (Fin n → Bool) where
  K := (Fin n → Bool) × (Fin n → Bool)
  p := fun _ => ((4 : ℝ) ^ n)⁻¹
  U := fun k => pauli k.1 k.2

end CityQOTP


