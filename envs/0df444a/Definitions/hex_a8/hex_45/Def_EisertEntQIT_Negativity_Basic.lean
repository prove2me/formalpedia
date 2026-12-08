-- Prove2me | Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic
-- name    : EisertEntQIT_Negativity_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:04:58.084049+00:00
-- url     : https://prove2.me/theorems/a84574b1-541d-570b-a8bb-c1897e55828f
-- title:
--   Bipartite states, partial transpose $\sigma^{T_B}$, trace norm, separable states, local generalized measurements and entanglement monotones
-- statement:
--   Let $\mathcal H=\mathbb C^m\otimes\mathbb C^n$ with finite index sets $m$ (Alice) and $n$ (Bob); operators on $\mathcal H$ are matrices indexed by pairs $(a,b)$ in the product basis.
--
--   - **States** (p. 8). $\rho$ is a state if $\rho\ge0$ (positive semidefinite, hence Hermitian) and $\operatorname{tr}\rho=1$.
--   - **Partial transpose** (Eq. (1.27), p. 16). $(\rho^{T_B})_{(a,b),(a',b')}=\rho_{(a,b'),(a',b)}$. Partial traces: $\operatorname{tr}_A[\rho]_{b,b'}=\sum_a\rho_{(a,b),(a,b')}$ and $\operatorname{tr}_B[\rho]_{a,a'}=\sum_b\rho_{(a,b),(a',b)}$.
--   - **Modulus and trace norm** (footnote 1, p. 21). $|A|=(A^\dagger A)^{1/2}$ (the positive square root, via the functional calculus) and $\|A\|=\operatorname{tr}|A|=\operatorname{tr}\sqrt{A^\dagger A}$.
--   - **Separable states** $\mathcal D(\mathcal H)$ (Eq. (1.24), p. 15). $\rho=\sum_{i=1}^k p_i\,\rho_A^{(i)}\otimes\rho_B^{(i)}$ with $p_i\ge0$, $\sum_ip_i=1$ and states $\rho_A^{(i)}$, $\rho_B^{(i)}$.
--   - **Local generalized measurements** (Eq. (2.2)). Alice's measurement is a family of Kraus operators $A_{i,j}$ on $\mathbb C^m$ (outcome $i$, Kraus index $j$) with $\sum_i\sum_jA_{i,j}^\dagger A_{i,j}=\mathbb 1_A$, acting as $A_{i,j}\otimes\mathbb 1_B$. Outcome $i$ has unnormalized operator $X_i=\sum_j(A_{i,j}\otimes\mathbb 1_B)\sigma(A_{i,j}\otimes\mathbb 1_B)^\dagger$, probability $p_i=\operatorname{tr}X_i$ and final state $\sigma_i=X_i/p_i$. Bob's measurements are the same with $\mathbb 1_A\otimes B_{i,j}$. The expected value of $E$ is $\sum_ip_iE(\sigma_i)$; an outcome with $p_i=0$ contributes $0$.
--   - **Entanglement monotone** (§2.2.1). $E$ is an entanglement monotone if (i) $E(\sigma)\ge0$ for all states and $E(\sigma)=0$ for all separable states; (ii) $E(\sum_ip_i\sigma_i)\le\sum_ip_iE(\sigma_i)$ for finitely many states $\sigma_i$ and weights $p_i\ge0$ summing to $1$; (iii) for every state $\sigma$ and every local generalized measurement by Alice, $E(\sigma)\ge\sum_ip_iE(\sigma_i)$, and the same for every local generalized measurement by Bob.
--
--   **Formalization Note** $E$ is a real function on all matrices; conditions (i)–(iii) only evaluate it on states (and on $0$ with weight $0$ for zero-probability outcomes). A single finite Kraus index set is used for all outcomes; a varying number of Kraus operators per outcome is the special case padded with zero operators, which changes no $p_i$ and no $\sigma_i$. The lemma `partialTransposeB_isHermitian` (with proof) records that $\rho^{T_B}$ is Hermitian when $\rho$ is.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, §1 (pp. 8, 13, 15, 16), footnote 1 p. 21, §2.2.1 conditions (i)-(iii), pp. 20-21

import Mathlib

set_option autoImplicit false

/-!
# Bipartite states, partial transpose, trace norm, separability, local measurements and
# entanglement monotones

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1:
states (p. 8), separable states `D(H)` (Eq. (1.24), p. 15), partial transpose with respect to `B`
(Eq. (1.27), p. 16), trace norm `‖A‖ = tr|A| = tr √(A†A)` (footnote 1, p. 21), and the three
conditions (i)–(iii) of an entanglement monotone (§2.2.1, pp. 20–21, Eqs. (2.1)–(2.3)).

Conventions.
* `H = ℂ^m ⊗ ℂ^n` with finite index types `m` (Alice) and `n` (Bob); a bipartite operator is a
  matrix indexed by `m × n` in the product basis `|a⟩ ⊗ |b⟩`.
* `|A| = (A†A)^{1/2}` via Mathlib's continuous functional calculus for Hermitian matrices.
* A local generalized measurement of Alice is a family of Kraus operators `A i j` (outcome `i`,
  Kraus index `j`) with `∑ᵢ ∑ⱼ A i j† A i j = 1_A`, acting as `A i j ⊗ 1_B`; Bob's is analogous
  with `1_A ⊗ B i j`. The outcome probability is `pᵢ = tr ∑ⱼ (A i j ⊗ 1) σ (A i j ⊗ 1)†` and the
  post-measurement state is `σᵢ = pᵢ⁻¹ ∑ⱼ (A i j ⊗ 1) σ (A i j ⊗ 1)†`. In the average
  `∑ᵢ pᵢ E(σᵢ)` an outcome with `pᵢ = 0` contributes `0 · E(…) = 0`, as in the book.
-/

namespace EisertEntQIT.Negativity

open Matrix
open scoped Kronecker ComplexOrder

/-- A (density) state: a positive semidefinite matrix of unit trace (p. 8). Positive
semidefiniteness includes self-adjointness. -/
def IsState {d : Type} [Fintype d] (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial transpose with respect to `B` (Eq. (1.27), p. 16):
`(ρ^{T_B})_{(a,b),(a',b')} = ρ_{(a,b'),(a',b)}`. -/
def partialTransposeB {m n : Type} (ρ : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  fun x y => ρ (x.1, y.2) (y.1, x.2)

/-- Partial trace over `A`, `tr_A[ρ]`, an operator on `ℂ^n` (Bob's marginal). -/
def partialTraceA {m n : Type} [Fintype m] (ρ : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  fun b b' => ∑ a, ρ (a, b) (a, b')

/-- Partial trace over `B`, `tr_B[ρ]`, an operator on `ℂ^m` (Alice's marginal). -/
def partialTraceB {m n : Type} [Fintype n] (ρ : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  fun a a' => ∑ b, ρ (a, b) (a', b)

/-- The modulus `|A| = (A†A)^{1/2}` of a square complex matrix (footnote 1, p. 21; for Hermitian
`B` this is `(B²)^{1/2}`, p. 25 and Eq. (7.25)). -/
noncomputable def matAbs {d : Type} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) :
    Matrix d d ℂ :=
  cfc Real.sqrt (Aᴴ * A)

/-- The trace norm `‖A‖ = tr|A| = tr √(A†A)` (footnote 1, p. 21). -/
noncomputable def traceNorm {d : Type} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) : ℝ :=
  (matAbs A).trace.re

/-- Separable states `D(H)` (Eq. (1.24), p. 15): finite convex combinations
`ρ = ∑ᵢ pᵢ ρ_A^{(i)} ⊗ ρ_B^{(i)}` of product states with `0 ≤ pᵢ`, `∑ pᵢ = 1`. -/
def IsSeparable {m n : Type} [Fintype m] [Fintype n] (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (ρA : Fin k → Matrix m m ℂ) (ρB : Fin k → Matrix n n ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsState (ρA i)) ∧ (∀ i, IsState (ρB i)) ∧
      ρ = ∑ i, (p i : ℂ) • (ρA i ⊗ₖ ρB i)

/-- Unnormalized post-measurement operator of one outcome of a local measurement by Alice with
Kraus operators `A j` (Eq. (2.2)): `∑ⱼ (A j ⊗ 1_B) σ (A j ⊗ 1_B)†`. -/
def aliceBranch {m n κ : Type} [Fintype m] [Fintype n] [DecidableEq n] [Fintype κ]
    (A : κ → Matrix m m ℂ) (σ : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  ∑ j, (A j ⊗ₖ (1 : Matrix n n ℂ)) * σ * (A j ⊗ₖ (1 : Matrix n n ℂ))ᴴ

/-- Unnormalized post-measurement operator of one outcome of a local measurement by Bob with
Kraus operators `B j`: `∑ⱼ (1_A ⊗ B j) σ (1_A ⊗ B j)†`. -/
def bobBranch {m n κ : Type} [Fintype m] [DecidableEq m] [Fintype n] [Fintype κ]
    (B : κ → Matrix n n ℂ) (σ : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  ∑ j, ((1 : Matrix m m ℂ) ⊗ₖ B j) * σ * ((1 : Matrix m m ℂ) ⊗ₖ B j)ᴴ

/-- The expected value `∑ᵢ pᵢ E(σᵢ)` of `E` over the outcomes of a selective operation with
unnormalized outcome operators `X i`: `pᵢ = Re tr Xᵢ` and `σᵢ = pᵢ⁻¹ Xᵢ` (Eqs. (2.2)–(2.3)).
An outcome with `pᵢ = 0` contributes `0`. -/
noncomputable def expectedValue {d ι : Type} [Fintype d] [Fintype ι] (E : Matrix d d ℂ → ℝ)
    (X : ι → Matrix d d ℂ) : ℝ :=
  ∑ i, (X i).trace.re * E (((X i).trace.re)⁻¹ • X i)

/-- `E` is an **entanglement monotone** on `S(ℂ^m ⊗ ℂ^n)` (§2.2.1, pp. 20–21):
(i) `E(σ) ≥ 0` for every state and `E(σ) = 0` for every separable state;
(ii) convexity, Eq. (2.1), for every finite convex combination of states;
(iii) for every local generalized measurement by Alice (Kraus operators `A i j ⊗ 1_B`,
`∑ᵢ ∑ⱼ A i j† A i j = 1_A`) and every state `σ`, `E(σ) ≥ ∑ᵢ pᵢ E(σᵢ)` (Eqs. (2.2)–(2.3)), and the
same for every local generalized measurement by Bob. -/
def IsEntanglementMonotone {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (E : Matrix (m × n) (m × n) ℂ → ℝ) : Prop :=
  -- (i)
  (∀ σ : Matrix (m × n) (m × n) ℂ, IsState σ → 0 ≤ E σ) ∧
  (∀ σ : Matrix (m × n) (m × n) ℂ, IsSeparable σ → E σ = 0) ∧
  -- (ii)
  (∀ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Matrix (m × n) (m × n) ℂ),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, IsState (σ i)) →
      E (∑ i, (p i : ℂ) • σ i) ≤ ∑ i, p i * E (σ i)) ∧
  -- (iii), Alice
  (∀ (ι κ : Type) [Fintype ι] [Fintype κ] (A : ι → κ → Matrix m m ℂ),
    ∑ i, ∑ j, (A i j)ᴴ * A i j = 1 →
    ∀ σ : Matrix (m × n) (m × n) ℂ, IsState σ →
      expectedValue E (fun i => aliceBranch (A i) σ) ≤ E σ) ∧
  -- (iii), Bob
  (∀ (ι κ : Type) [Fintype ι] [Fintype κ] (B : ι → κ → Matrix n n ℂ),
    ∑ i, ∑ j, (B i j)ᴴ * B i j = 1 →
    ∀ σ : Matrix (m × n) (m × n) ℂ, IsState σ →
      expectedValue E (fun i => bobBranch (B i) σ) ≤ E σ)

/-- The partial transpose of a Hermitian matrix is Hermitian. -/
theorem partialTransposeB_isHermitian {m n : Type} {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.IsHermitian) : (partialTransposeB ρ).IsHermitian := by
  ext x y
  have := congrFun (congrFun hρ (x.1, y.2)) (y.1, x.2)
  simpa [partialTransposeB, Matrix.conjTranspose_apply] using this

end EisertEntQIT.Negativity


