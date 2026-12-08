-- Prove2me | Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic
-- name    : EisertEntQIT_ModifiedREE_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:05:17.362875+00:00
-- url     : https://prove2.me/theorems/5fddd050-8d01-5208-92b3-72bcb3bae7e0
-- title:
--   Partial traces, partial transpose, separable and PPT states, local measurements and entanglement monotones (conditions (i)–(iii))
-- statement:
--   A bipartite operator on $\mathcal H_A\otimes\mathcal H_B$ is a complex matrix indexed by $a\times b$ (Alice first; the book's $\mathcal H=\mathbb C^N\otimes\mathbb C^N$ is $a=b=\mathrm{Fin}\,N$). States are density operators (positive semidefinite, trace one; published `WildeQIT.IsDensityOperator`).
--
--   * $A\otimes 1_B$, $1_A\otimes B$ and $X\otimes Y$ are Kronecker products; $\operatorname{tr}_A[\rho]$ (an operator on $\mathcal H_B$) and $\operatorname{tr}_B[\rho]$ (on $\mathcal H_A$) are the partial traces.
--   * The partial transpose with respect to Alice (Eq. (1.27), p. 16): $(\rho^{T_A})_{(i,j),(i',j')}=\rho_{(i',j),(i,j')}$.
--   * **Separable states** $\mathcal D(\mathcal H)$ (Eq. (1.24), p. 15): $\rho=\sum_{i=1}^n p_i\,\rho_A^{(i)}\otimes\rho_B^{(i)}$ with $p_i\ge0$, $\sum_ip_i=1$, and states $\rho_A^{(i)}$, $\rho_B^{(i)}$; this is `EisertEntQIT.Negativity.IsSeparable`, imported from the shared item `EisertEntQIT.Negativity.Basic` and used in condition (i).
--   * **PPT states** $\mathcal P(\mathcal H)$ (p. 16): states with $\rho^{T_A}\ge0$.
--   * $|\psi\rangle\langle\psi|$ for a vector $\psi$, and unit vectors $\sum_i|\psi_i|^2=1$.
--   * For one outcome of a generalized measurement with Kraus operators $K_j$: the probability $p=\operatorname{tr}[\sum_jK_j\sigma K_j^\dagger]$ and the post-measurement state $\sum_jK_j\sigma K_j^\dagger/p$ (the zero matrix when $p=0$).
--   * **Entanglement monotone** (§2.2.1, pp. 20–21): a functional $E$ with values in $[0,+\infty]$ such that (i) $E(\sigma)\ge0$ on states and $E(\sigma)=0$ on separable states; (ii) $E(\sum_{i=1}^np_i\sigma_i)\le\sum_ip_iE(\sigma_i)$ for states $\sigma_i$ and a probability vector $p$ (2.1); (iii) for a local generalized measurement of Alice with Kraus operators $A_{i,j}$, $\sum_i\sum_jA_{i,j}^\dagger A_{i,j}=1_A$, outcome states $\sigma_i=\sum_j(A_{i,j}\otimes1_B)\sigma(A_{i,j}\otimes1_B)^\dagger/p_i$ with probabilities $p_i$ (2.2), $E(\sigma)\ge\sum_ip_iE(\sigma_i)$ (2.3), and likewise for Bob.
--   * $\sigma\otimes\rho$ for $\sigma$ on $\mathcal H_A^{(1)}\otimes\mathcal H_B^{(1)}$ and $\rho$ on $\mathcal H_A^{(2)}\otimes\mathcal H_B^{(2)}$, regrouped on $(\mathcal H_A^{(1)}\otimes\mathcal H_A^{(2)})\otimes(\mathcal H_B^{(1)}\otimes\mathcal H_B^{(2)})$ (Fig. 2.1, p. 31).
--
--   **Formalization Note** Values of $E$ lie in `EReal`; products $p\cdot E$ use $0\cdot(+\infty)=0$. Condition (iii) is imposed for both parties ("if one of the parties performs a local generalized measurement"). The book's condition (i) writes $E:\mathcal S(\mathcal H)\to\mathbb R$; the predicate allows $+\infty$ because the book applies the notion to $E_1$, which takes the value $+\infty$ (p. 33); statements whose functional is real-valued assert finiteness separately. The separable states are not redeclared here: the module imports `EisertEntQIT.Negativity.Basic` and uses its `IsSeparable` (finite convex combinations of product states, with `IsState` = positive semidefinite and trace one, the same as `WildeQIT.IsDensityOperator`). It is kept local rather than reusing the published `HorodeckiBoundKey.IsSeparable` (same body), which would import the 13-module `Dependency50_P24` bundle and `QAlgorithms.IsDensityMatrix`.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Eqs. (1.24), (1.27), (2.1)–(2.3), (2.48), pp. 15–16, 20–21, 31

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic

open scoped ComplexOrder

/-!
# Bipartite states, partial traces, separable and PPT states, local measurements, and
# entanglement monotones (Eisert, *Entanglement in Quantum Information Theory*, Ch. 1–2)

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1.

A bipartite operator on `H_A ⊗ H_B` is a complex matrix indexed by `a × b`, Alice's index first;
`a`, `b` are finite types (the book's `H = ℂ^N ⊗ ℂ^N` is `a = b = Fin N`). States are the published
`WildeQIT.IsDensityOperator` (positive semidefinite, trace one; p. 8, PDF 18).
-/

namespace EisertEntQIT.ModifiedREE

open Matrix WildeQIT

variable {a b : Type} [Fintype a] [Fintype b]

/-- `A ⊗ 1_B`: an operator `A` of Alice acting on the bipartite system. -/
def liftA [DecidableEq b] (A : Matrix a a ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.kroneckerMap (· * ·) A (1 : Matrix b b ℂ)

/-- `1_A ⊗ B`: an operator `B` of Bob acting on the bipartite system. -/
def liftB [DecidableEq a] (B : Matrix b b ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix a a ℂ) B

/-- The product operator `X ⊗ Y` on `a × b` (Kronecker product, Alice first). -/
def prodOp (X : Matrix a a ℂ) (Y : Matrix b b ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.kroneckerMap (· * ·) X Y

/-- `tr_A[ρ]`, the partial trace over Alice's system: an operator on `H_B`. -/
def trA (ρ : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  Matrix.of fun j j' => ∑ i, ρ (i, j) (i, j')

/-- `tr_B[ρ]`, the partial trace over Bob's system: an operator on `H_A`. -/
def trB (ρ : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  Matrix.of fun i i' => ∑ j, ρ (i, j) (i', j)

/-- `ρ^{T_A}`, the partial transpose with respect to Alice in the product basis (Eq. (1.27),
p. 16, PDF 26): `(ρ^{T_A})_{(i,j),(i',j')} = ρ_{(i',j),(i,j')}`. -/
def ptA (ρ : Matrix (a × b) (a × b) ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun x y => ρ (y.1, x.2) (x.1, y.2)

/-- **PPT states** `P(H)` (p. 16, PDF 26): a state `ρ` with `ρ^{T_A} ≥ 0`. -/
def IsPPT (ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  IsDensityOperator ρ ∧ (ptA ρ).PosSemidef

/-- The pure state `|ψ⟩⟨ψ|` of a vector `ψ`. -/
def pureState {n : Type} (ψ : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec ψ (star ψ)

/-- A unit vector: `∑ |ψ_i|² = 1`. -/
def IsUnitVector {n : Type} [Fintype n] (ψ : n → ℂ) : Prop := ∑ i, ‖ψ i‖ ^ 2 = 1

/-- The unnormalized post-measurement operator `∑_j K_j σ K_j†` of one outcome with Kraus
operators `K_j`. -/
def branch {n κ : Type} [Fintype n] [Fintype κ] (K : κ → Matrix n n ℂ) (σ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ∑ j, K j * σ * (K j)ᴴ

/-- The probability `p = tr[∑_j K_j σ K_j†]` of one outcome (Eq. (2.2), p. 21, PDF 31). -/
noncomputable def branchProb {n κ : Type} [Fintype n] [Fintype κ] (K : κ → Matrix n n ℂ)
    (σ : Matrix n n ℂ) : ℝ :=
  (branch K σ).trace.re

/-- The normalized post-measurement state `∑_j K_j σ K_j† / p` of one outcome (Eq. (2.2)).
For `p = 0` it is the zero matrix (Lean's `0⁻¹ = 0`); it then enters every average with
weight `p = 0`. -/
noncomputable def postState {n κ : Type} [Fintype n] [Fintype κ] (K : κ → Matrix n n ℂ)
    (σ : Matrix n n ℂ) : Matrix n n ℂ :=
  ((branchProb K σ : ℂ))⁻¹ • branch K σ

/-- **Entanglement monotone** (conditions (i)–(iii), §2.2.1, pp. 20–21, PDF 30–31), for a
functional `E` with values in `[0, +∞]` (`EReal`; the book applies the notion to `E_1`, which
"maps `S(H)` on `ℝ ∪ {∞}`", p. 33, PDF 43):

* (i) `E(σ) ≥ 0` for every state, and `E(σ) = 0` for every separable state;
* (ii) convexity (2.1): `E(∑_{i=1}^n p_i σ_i) ≤ ∑_i p_i E(σ_i)` for states `σ_i` and a
  probability vector `p`;
* (iii) monotonicity under local generalized measurements (2.2)–(2.3), for Alice and for Bob:
  if the party implements outcomes `i` with Kraus operators `A_{i,j}`,
  `∑_i ∑_j A_{i,j}† A_{i,j} = 1`, leading to `σ_i = ∑_j (A_{i,j} ⊗ 1)σ(A_{i,j} ⊗ 1)† / p_i` with
  probability `p_i = tr[∑_j A_{i,j} σ A_{i,j}†]`, then `E(σ) ≥ ∑_i p_i E(σ_i)`.

Products `p · E` are taken in `EReal`, where `0 · (+∞) = 0`. -/
def IsEntanglementMonotone [DecidableEq a] [DecidableEq b]
    (E : Matrix (a × b) (a × b) ℂ → EReal) : Prop :=
  (∀ σ, IsDensityOperator σ → 0 ≤ E σ) ∧
  (∀ σ, EisertEntQIT.Negativity.IsSeparable σ → E σ = 0) ∧
  (∀ (n : ℕ) (p : Fin n → ℝ) (σ : Fin n → Matrix (a × b) (a × b) ℂ),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, IsDensityOperator (σ i)) →
      E (∑ i, (p i : ℂ) • σ i) ≤ ∑ i, ((p i : ℝ) : EReal) * E (σ i)) ∧
  (∀ (ι κ : Type) [Fintype ι] [Fintype κ] (A : ι → κ → Matrix a a ℂ)
      (σ : Matrix (a × b) (a × b) ℂ),
    IsDensityOperator σ → ∑ i, ∑ j, (A i j)ᴴ * A i j = 1 →
      ∑ i, ((branchProb (fun j => liftA (b := b) (A i j)) σ : ℝ) : EReal) *
          E (postState (fun j => liftA (b := b) (A i j)) σ) ≤ E σ) ∧
  (∀ (ι κ : Type) [Fintype ι] [Fintype κ] (B : ι → κ → Matrix b b ℂ)
      (σ : Matrix (a × b) (a × b) ℂ),
    IsDensityOperator σ → ∑ i, ∑ j, (B i j)ᴴ * B i j = 1 →
      ∑ i, ((branchProb (fun j => liftB (a := a) (B i j)) σ : ℝ) : EReal) *
          E (postState (fun j => liftB (a := a) (B i j)) σ) ≤ E σ)

/-- `σ ⊗ ρ` for `σ` on `H_A^{(1)} ⊗ H_B^{(1)}` and `ρ` on `H_A^{(2)} ⊗ H_B^{(2)}`, regrouped as an
operator on `(H_A^{(1)} ⊗ H_A^{(2)}) ⊗ (H_B^{(1)} ⊗ H_B^{(2)})`: Alice holds both `A` factors, Bob
both `B` factors (§2.2.5, Fig. 2.1, p. 31, PDF 41). -/
def tensorAcross {a₁ b₁ a₂ b₂ : Type} (σ : Matrix (a₁ × b₁) (a₁ × b₁) ℂ)
    (ρ : Matrix (a₂ × b₂) (a₂ × b₂) ℂ) :
    Matrix ((a₁ × a₂) × (b₁ × b₂)) ((a₁ × a₂) × (b₁ × b₂)) ℂ :=
  Matrix.of fun x y => σ (x.1.1, x.2.1) (y.1.1, y.2.1) * ρ (x.1.2, x.2.2) (y.1.2, y.2.2)

end EisertEntQIT.ModifiedREE


