-- Prove2me | Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
-- name    : KDistinctLB_QueryModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:12.476484+00:00
-- url     : https://prove2.me/theorems/66c45735-0995-5202-8f05-dfe4c707ec55
-- title:
--   Quantum query algorithms with a phase oracle over $\mathbb Z_q$, uniform states, Fourier basis and $\mathcal X_{\le t}$
-- statement:
--   Fix $n\ge 1$ input positions and an alphabet $\mathbb Z_q$ (the additive group modulo $q$). An input string is $x=(x_1,\dots,x_n)\in\mathbb Z_q^n$, and $\omega_q=e^{2\pi i/q}$.
--
--   1. **Space of the algorithm.** $\mathcal A=\mathcal I\otimes\mathcal C\otimes\mathcal W$, where $\mathcal I=\mathbb C^n$ stores a queried index, $\mathcal C=\mathbb C^q$ stores an element of $\mathbb Z_q$ and $\mathcal W$ is an arbitrary (finite-dimensional) working register.
--   2. **Phase oracle.** $O_x|i\rangle|c\rangle=\omega_q^{c x_i}|i\rangle|c\rangle$, the identity on $\mathcal W$ (Eq. (3.3)).
--   3. **Algorithm.** Input-independent unitaries $U_0,U_1,\dots$ on $\mathcal A$, an initial unit vector $|0\rangle_{\mathcal A}$, and a final orthogonal measurement $\{\Pi_\rho\}_{\rho\in R}$ (Hermitian projectors, pairwise orthogonal, summing to the identity). An algorithm making $T$ queries is $U_TO_xU_{T-1}\cdots O_xU_0$.
--   4. **States on one input** (Eq. (3.4)): $\psi_{x,0}=|0\rangle_{\mathcal A}$, $\psi'_{x,t}=U_t\psi_{x,t}$, $\psi_{x,t+1}=O_x\psi'_{x,t}$; $\psi'_{x,T}$ is the final state.
--   5. **Uniform states** (Definition 3.1): on $\mathcal X\otimes\mathcal A$ with $\mathcal X=\mathbb C^{\mathbb Z_q^n}$,
--   $$\psi_0=q^{-n/2}\sum_x|x\rangle_{\mathcal X}|0\rangle_{\mathcal A},\qquad \psi'_t=(I\otimes U_t)\psi_t,\qquad \psi_{t+1}=O\psi'_t,$$
--   where $O|x\rangle|i\rangle|c\rangle=\omega_q^{cx_i}|x\rangle|i\rangle|c\rangle$ is the combined oracle (Eq. (3.9)); also $O_{i,c}|x\rangle=\omega_q^{cx_i}|x\rangle$ on $\mathcal X$ (Eq. (3.10)).
--   6. **Fourier basis** of $\mathcal X$: $|\hat\sigma\rangle=q^{-n/2}\sum_x\omega_q^{\sum_i\sigma(i)x_i}|x\rangle$ for $\sigma\in\mathbb Z_q^n$ (Eqs. (3.15)–(3.16)); $\operatorname{supp}\sigma=\{i:\sigma(i)\neq0\}$ and $|\sigma|=|\operatorname{supp}\sigma|$.
--   7. $\mathcal X_{\le t}=\operatorname{span}\{|\hat\sigma\rangle:|\sigma|\le t\}$ (Eq. (3.20)), and $\psi\in\mathcal H\otimes\mathcal A$ means that every coefficient vector of $\psi$ along a basis vector of $\mathcal A$ lies in $\mathcal H$.
--
--   This is the model in which all lower bounds of the mission are stated.
--
--   **Formalization Note** The oracle on $\mathcal I\otimes\mathcal C$ and the roots of unity $\omega_q^a$ are the published `SelectiveDPT.phaseOracle` and `SelectiveDPT.rootPow` (the same $d$-ary phase oracle with $d=q$); the index type of $\mathcal A$ is $([n]\times\mathbb Z_q)\times\mathcal W$. $[n]$ is `Fin n`, $\mathbb Z_q$ is `ZMod q`, every space $\mathbb C^\iota$ is `EuclideanSpace ℂ ι` and tensor products are spaces over product index types; operators are matrices applied with `app`. `QueryAlg` keeps a whole sequence $U_0,U_1,\dots$; an algorithm making $T$ queries uses only $U_0,\dots,U_T$. The initial state is any unit vector, which gives the same set of algorithms because $U_0$ is arbitrary.
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, pp. 10–14, Section 3.2 (Eqs. (3.2)–(3.6)), Section 3.3 (Eqs. (3.7)–(3.20), Definition 3.1)

import Mathlib
import Definitions.hex_39.hex_16.Def_SelectiveDPT_phaseOracle

/-!
# The quantum query model with a phase oracle over `ℤ_q` (Belovs, Section 3.1–3.3)

A. Belovs, *Tight Quantum Lower Bound for k-Distinctness*, arXiv:2604.05133v2,
Section 3.1 (p. 10), Section 3.2 (pp. 10–11, Eqs. (3.2)–(3.6)),
Section 3.3 (pp. 11–14, Eqs. (3.7)–(3.20), Definition 3.1).

Conventions.
* `[n]` is `Fin n`, `ℤ_q` is `ZMod q`, an input string is `x : Fin n → ZMod q`.
* Every finite-dimensional space `ℂ^ι` is `EuclideanSpace ℂ ι`; a tensor product `ℂ^ι ⊗ ℂ^κ`
  is `ℂ^{ι × κ}`.  Operators are matrices; `app K v` applies the matrix `K` to the vector `v`.
* The space of the algorithm is `A = I ⊗ C ⊗ W` with index type `(Fin n × ZMod q) × W`,
  `W` an arbitrary finite type (the working register).
* The phase oracle on `I ⊗ C` and the roots of unity `ω_q^a` are the published
  `SelectiveDPT.phaseOracle` and `SelectiveDPT.rootPow`.
-/

noncomputable section

open scoped Kronecker

namespace KDistinctLB

/-- Input strings `x = (x_1, …, x_n) ∈ ℤ_q^n`. -/
abbrev Inp (n q : ℕ) : Type := Fin n → ZMod q

/-- Index set of the space `A = I ⊗ C ⊗ W` of the algorithm (`I = ℂ^n`, `C = ℂ^q`,
`W` the working register). -/
abbrev Reg (n q : ℕ) (W : Type*) : Type _ := (Fin n × ZMod q) × W

/-- `ω_q^a = e^{2π i a / q}` for `a ∈ ℤ_q` (with `a` read as its representative in `{0,…,q-1}`);
this is the published `SelectiveDPT.rootPow`. -/
abbrev zeta (q : ℕ) (a : ZMod q) : ℂ := SelectiveDPT.rootPow q a

/-- Apply a matrix `K : κ × ι` to a vector of `ℂ^ι`. -/
def app {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (K.mulVec (WithLp.ofLp v))

/-- `K ⊗ I_A`: an operator acting on the first tensor factor, identity on the second. -/
def liftA {ι κ α : Type*} [DecidableEq α] (K : Matrix κ ι ℂ) : Matrix (κ × α) (ι × α) ℂ :=
  K ⊗ₖ (1 : Matrix α α ℂ)

/-- `I ⊗ U`: an operator acting on the second tensor factor (the space `A`), identity on the
first. -/
def onA {ι α : Type*} [DecidableEq ι] (U : Matrix α α ℂ) : Matrix (ι × α) (ι × α) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ U

/-- An orthogonal measurement `{Π_ρ}_{ρ ∈ R}` on `ℂ^α`: Hermitian, idempotent, pairwise
orthogonal projectors summing to the identity. -/
def IsOrthMeas {α R : Type*} [Fintype α] [DecidableEq α] [Fintype R]
    (Pm : R → Matrix α α ℂ) : Prop :=
  (∀ ρ, (Pm ρ).IsHermitian) ∧ (∀ ρ, Pm ρ * Pm ρ = Pm ρ) ∧
    (∀ ρ ρ', ρ ≠ ρ' → Pm ρ * Pm ρ' = 0) ∧ ∑ ρ, Pm ρ = 1

/-- A quantum query algorithm (Section 3.2, Eq. (3.2)): input-independent unitaries
`U_0, U_1, …` on `A`, the initial unit vector `|0⟩_A`, and a final orthogonal measurement
`{Π_ρ}_{ρ ∈ R}` on `A`.  An algorithm *making `T` queries* is `U_T O_x U_{T-1} ⋯ O_x U_0`; its
unitaries `U_t` with `t > T` are never used. -/
structure QueryAlg (n q : ℕ) [NeZero q] (W R : Type*) [Fintype W] [DecidableEq W]
    [Fintype R] where
  /-- the initial state `|0⟩_A` -/
  init : EuclideanSpace ℂ (Reg n q W)
  init_norm : ‖init‖ = 1
  /-- the unitary `U_t` -/
  U : ℕ → Matrix.unitaryGroup (Reg n q W) ℂ
  /-- the final orthogonal measurement `Π_ρ` -/
  meas : R → Matrix (Reg n q W) (Reg n q W) ℂ
  meas_orth : IsOrthMeas meas

variable {n q : ℕ} [NeZero q] {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R]

/-- The input oracle `O_x : |i⟩|c⟩ ↦ ω_q^{c x_i}|i⟩|c⟩` (Eq. (3.3)) on `I ⊗ C`, i.e. the published
`SelectiveDPT.phaseOracle x`, tensored with the identity on `W`. -/
def oracle (x : Inp n q) : Matrix (Reg n q W) (Reg n q W) ℂ :=
  SelectiveDPT.phaseOracle x ⊗ₖ (1 : Matrix W W ℂ)

/-- `ψ_{x,t}`: the state of the algorithm on input `x` after the `t`-th query (Eq. (3.4)):
`ψ_{x,0} = |0⟩_A`, `ψ_{x,t+1} = O_x U_t ψ_{x,t}`. -/
def QueryAlg.st (A : QueryAlg n q W R) (x : Inp n q) : ℕ → EuclideanSpace ℂ (Reg n q W)
  | 0 => A.init
  | t + 1 => app (oracle x) (app (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ) (A.st x t))

/-- `ψ'_{x,t} = U_t ψ_{x,t}`: the state before the `(t+1)`-st query (Eq. (3.4)); `ψ'_{x,T}` is
the final state of an algorithm making `T` queries. -/
def QueryAlg.st' (A : QueryAlg n q W R) (x : Inp n q) (t : ℕ) : EuclideanSpace ℂ (Reg n q W) :=
  app (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ) (A.st x t)

/-- The combined input oracle `O : |x⟩|i⟩|c⟩ ↦ ω_q^{c x_i}|x⟩|i⟩|c⟩` on `X ⊗ A` (Eq. (3.9)),
identity on `W`. -/
def combOracleX : Matrix (Inp n q × Reg n q W) (Inp n q × Reg n q W) ℂ :=
  Matrix.diagonal fun p => zeta q (p.2.1.2 * p.1 p.2.1.1)

/-- `O_{i,c} : X → X, |x⟩ ↦ ω_q^{c x_i}|x⟩` (Eq. (3.10)). -/
def oracleX (i : Fin n) (c : ZMod q) : Matrix (Inp n q) (Inp n q) ℂ :=
  Matrix.diagonal fun x => zeta q (c * x i)

/-- The uniform initial state `ψ_0 = q^{-n/2} Σ_x |x⟩_X ⊗ |0⟩_A` (Eq. (3.8)). -/
def QueryAlg.unifInit (A : QueryAlg n q W R) : EuclideanSpace ℂ (Inp n q × Reg n q W) :=
  WithLp.toLp 2 fun p => ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * A.init p.2

/-- The uniform states `ψ_t` of the algorithm (Definition 3.1, Eq. (3.12)):
`ψ_0` as in (3.8), `ψ_{t+1} = O (I_X ⊗ U_t) ψ_t`. -/
def QueryAlg.psi (A : QueryAlg n q W R) : ℕ → EuclideanSpace ℂ (Inp n q × Reg n q W)
  | 0 => A.unifInit
  | t + 1 => app (combOracleX (n := n) (q := q) (W := W))
      (app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ)) (A.psi t))

/-- The uniform states `ψ'_t = (I_X ⊗ U_t) ψ_t` (Definition 3.1, Eq. (3.12)). -/
def QueryAlg.psi' (A : QueryAlg n q W R) (t : ℕ) : EuclideanSpace ℂ (Inp n q × Reg n q W) :=
  app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ)) (A.psi t)

/-- The Fourier basis vector `|σ̂⟩_X = q^{-n/2} Σ_x ω_q^{Σ_i σ(i) x_i} |x⟩_X` of `X`
(Eqs. (3.15)–(3.16)), for `σ ∈ ℤ_q^n`. -/
def fourier (σ : Inp n q) : EuclideanSpace ℂ (Inp n q) :=
  WithLp.toLp 2 fun x => ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * zeta q (∑ i, σ i * x i)

/-- The support `supp(σ) = {i : σ(i) ≠ 0}` of `σ : [n] → ℤ_q` (Section 3.1); `|σ|` is its
cardinality. -/
def supp (σ : Inp n q) : Finset (Fin n) :=
  Finset.univ.filter fun i => σ i ≠ 0

/-- `X_{≤t} = span{ |σ̂⟩ : |σ| ≤ t }` (Eq. (3.20)). -/
def Xle (n q : ℕ) [NeZero q] (t : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Inp n q)) :=
  Submodule.span ℂ {v | ∃ σ : Inp n q, (supp σ).card ≤ t ∧ v = fourier σ}

/-- `ψ ∈ H ⊗ ℂ^α` for a subspace `H ⊆ ℂ^ι`: every slice `ψ(·, a)` (the coefficient vector of
the basis vector `|a⟩`) lies in `H`. -/
def InTensor {ι α : Type*} (H : Submodule ℂ (EuclideanSpace ℂ ι))
    (ψ : EuclideanSpace ℂ (ι × α)) : Prop :=
  ∀ a : α, (WithLp.toLp 2 fun i => ψ (i, a) : EuclideanSpace ℂ ι) ∈ H

end KDistinctLB


