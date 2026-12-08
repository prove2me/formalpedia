-- Prove2me | Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic
-- name    : EisertEntQIT_SchmidtMeasure_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:05:02.262796+00:00
-- url     : https://prove2.me/theorems/e21c0384-e0be-5362-ac2a-50a6424a48ef
-- title:
--   Schmidt measure $E_S$ (Eqs. (2.129)-(2.132)), fully separable states (Eq. (2.133)), local measurements and entanglement monotones (conditions (i)-(iii))
-- statement:
--   The system is $\mathcal H=\mathcal H_{A_1}\otimes\cdots\otimes\mathcal H_{A_N}$ (Eq. (2.124)), party $A_k$ holding $\mathbb C^{d_k}$ with a computational basis indexed by a finite set $\iota_k$. Operators are matrices indexed by the configurations $x=(x_1,\dots,x_N)$.
--
--   * A **state** is a positive semidefinite operator of trace one; a **pure state** is $|\psi\rangle\langle\psi|$ for a unit vector $\psi$.
--   * A **product vector** is $|\varphi^{(1)}\rangle\otimes\cdots\otimes|\varphi^{(N)}\rangle$.
--   * For a vector $\psi$, $r(\psi)$ is the minimal number $R$ of product terms in a decomposition $|\psi\rangle=\sum_{i=1}^R\alpha_i|\psi^{(i)}\rangle_{A_1}\otimes\cdots\otimes|\phi^{(i)}\rangle_{A_N}$ (Eq. (2.129)), and the **Schmidt measure** of the pure state is $E_S(|\psi\rangle\langle\psi|)=\log_2 r$ (Eq. (2.130)).
--   * For an operator $\sigma$, $E_S(\sigma)=\inf\sum_j p_j\log_2 r(\varphi_j)$ over all finite decompositions $\sigma=\sum_j p_j|\varphi_j\rangle\langle\varphi_j|$ with unit vectors $\varphi_j$, $p_j\ge0$, $\sum_jp_j=1$ (the convex roof, Eqs. (2.131)-(2.132)).
--   * $\sigma$ is **fully separable** (Eq. (2.133)) if it has such a decomposition with every $\varphi_j$ a product vector.
--   * A **local generalized measurement** by party $A_k$: operators $A_{ij}$ on $\mathcal H_{A_k}$ (outcomes $i=1,\dots,K$, Kraus operators $j=1,\dots,J$ per outcome) with $\sum_{i,j}A_{ij}^\dagger A_{ij}=\mathbb 1$, acting as $A_{ij}\otimes\mathbb 1$ on $\mathcal H$. Outcome $i$ has probability $p_i=\operatorname{tr}[\sum_j(A_{ij}\otimes\mathbb 1)\sigma(A_{ij}\otimes\mathbb 1)^\dagger]$ and final state $\sigma_i=\sum_j(A_{ij}\otimes\mathbb 1)\sigma(A_{ij}\otimes\mathbb 1)^\dagger/p_i$ (Eqs. (2.2), (2.136)).
--   * A functional $E$ is an **entanglement monotone** if (i) $E(\sigma)\ge0$ for every state and $E(\sigma)=0$ for every fully separable $\sigma$; (ii) $E(\sum_ip_i\sigma_i)\le\sum_ip_iE(\sigma_i)$ for states $\sigma_i$ and probability weights $p_i$ (Eq. (2.1)); (iii) for every party $A_k$, every state $\sigma$ and every local generalized measurement of $A_k$, $E(\sigma)\ge\sum_ip_iE(\sigma_i)$ (Eq. (2.134)).
--
--   **Formalization Note** `Config ι = (k : Fin N) → ι k`; `ℂ^{d_k}` is `ι k = Fin d_k`. `tensorRank ψ = sInf {R | HasProductDecomp ψ R}`; the set is nonempty (expand in the product basis), and a unit vector has `tensorRank ≥ 1`. `schmidtMeasure σ` is the `sInf` of the value set of Eq. (2.131): the book writes "min"; the definition takes the infimum and does not assert that it is attained. For a state the value set is nonempty (spectral decomposition) and bounded below by $0$; for a matrix that is not a state it is empty and `sInf ∅ = 0`, a value no statement uses. Outcomes are indexed by `Fin K`, and Kraus operators per outcome by `Fin J` with one `J` for all outcomes (pad with zero operators). `postState` is the zero matrix when $p_i=0$, and every statement weights it by $p_i=0$. Splits (§2.3.1): $E_S$ with respect to a $k$-split is this definition for the grouped system, party $j$ of the split holding the product of its members' bases.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, §2.3, pp. 43-45, Eqs. (2.124), (2.129)-(2.134); §2.2.1, pp. 20-21, Eqs. (2.1)-(2.3)

import Mathlib

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.SchmidtMeasure

/-!
# N-partite states, the Schmidt measure and entanglement monotones

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, §2.3,
pp. 43-45 (Eqs. (2.124), (2.129)-(2.134)), and §2.2.1, pp. 20-21 (Eqs. (2.1)-(2.3)).

* The system is `H = H_{A_1} ⊗ … ⊗ H_{A_N}` (Eq. (2.124)). Party `k` has the local
  computational basis `ι k` (a finite type; `ℂ^{d_k}` is `ι k = Fin d_k`). A basis vector of `H`
  is a configuration `x : Config ι = (k : Fin N) → ι k`, a vector is a function
  `Config ι → ℂ` and an operator is a matrix indexed by `Config ι`.
* A **state** (density operator) is positive semidefinite with trace one; a **pure state**
  `|ψ⟩⟨ψ|` is `proj ψ` for a unit vector `ψ`.
* A **product vector** is `|φ^{(1)}⟩ ⊗ … ⊗ |φ^{(N)}⟩`, i.e. `x ↦ ∏_k φ^{(k)}(x_k)`.
* `tensorRank ψ` is the minimal number `R` of product terms in a decomposition
  `|ψ⟩ = Σ_{i=1}^R α_i |ψ^{(i)}⟩_{A_1} ⊗ … ⊗ |φ^{(i)}⟩_{A_N}` (Eq. (2.129)), and the **Schmidt
  measure** of the pure state is `E_S(|ψ⟩⟨ψ|) = log₂ r` (Eq. (2.130)).
* For a state `σ`, `E_S(σ)` is the convex roof (Eqs. (2.131)-(2.132)): the infimum of
  `Σ_i λ_i E_S(|ψ_i⟩⟨ψ_i|)` over all finite decompositions `σ = Σ_i λ_i |ψ_i⟩⟨ψ_i|` into pure
  states with weights `λ_i ∈ [0,1]` summing to one.
* A state is **fully separable** (Eq. (2.133)) if it is a convex combination of pure product
  states.
* A **local generalized measurement** by party `k` (Eqs. (2.2), (2.136)): outcomes
  `i = 1, …, K`, each with Kraus operators `A_{ij}` (`j = 1, …, J`) acting on `H_{A_k}` (as the
  identity on the other parties), `Σ_{i,j} A_{ij}† A_{ij} = 1`. Outcome `i` occurs with
  probability `p_i = tr[Σ_j A_{ij} σ A_{ij}†]` and leaves `σ_i = Σ_j A_{ij} σ A_{ij}† / p_i`
  (a partly selective measurement when `J > 1`).
* An **entanglement monotone** (conditions (i)-(iii), Eqs. (2.1), (2.133)-(2.134)) is a
  functional `E` on states that is nonnegative and vanishes on fully separable states, is
  convex, and does not increase on average under a local generalized measurement by any one of
  the parties.
-/

variable {N : ℕ}

/-- Basis configurations of `H = H_{A_1} ⊗ … ⊗ H_{A_N}`: party `k` holds the local basis
`ι k`. -/
abbrev Config (ι : Fin N → Type*) := (k : Fin N) → ι k

/-- Vectors of `H`. -/
abbrev Vec (ι : Fin N → Type*) := Config ι → ℂ

/-- Operators on `H`. -/
abbrev Op (ι : Fin N → Type*) := Matrix (Config ι) (Config ι) ℂ

variable {ι : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- A state (density operator) on `H`: positive semidefinite with trace one. -/
def IsDensity (σ : Op ι) : Prop :=
  σ.PosSemidef ∧ σ.trace = 1

/-- A unit vector: `⟨ψ|ψ⟩ = 1`. -/
def IsUnitVec (ψ : Vec ι) : Prop :=
  ∑ x, Complex.normSq (ψ x) = 1

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def proj (ψ : Vec ι) : Op ι :=
  vecMulVec ψ (star ψ)

/-- The product vector `|φ^{(1)}⟩ ⊗ … ⊗ |φ^{(N)}⟩`, `x ↦ ∏_k φ^{(k)}(x_k)`. -/
def productVec (φ : (k : Fin N) → ι k → ℂ) : Vec ι :=
  fun x => ∏ k, φ k (x k)

/-- `ψ` is a product vector. -/
def IsProductVec (ψ : Vec ι) : Prop :=
  ∃ φ : (k : Fin N) → ι k → ℂ, ψ = productVec φ

/-- Eq. (2.129): `ψ = Σ_{i=1}^R α_i |ψ^{(i)}⟩_{A_1} ⊗ … ⊗ |φ^{(i)}⟩_{A_N}` with `R` product
terms. -/
def HasProductDecomp (ψ : Vec ι) (R : ℕ) : Prop :=
  ∃ (α : Fin R → ℂ) (φ : Fin R → (k : Fin N) → ι k → ℂ), ψ = ∑ i, α i • productVec (φ i)

/-- The minimal number `r` of product terms in a decomposition (2.129) of `ψ` (the tensor rank;
for `N = 2` the Schmidt rank). A decomposition always exists (expand in the product basis). -/
noncomputable def tensorRank (ψ : Vec ι) : ℕ :=
  sInf {R : ℕ | HasProductDecomp ψ R}

/-- Eq. (2.130): the Schmidt measure of a pure state, `E_S(|ψ⟩⟨ψ|) = log₂ r`. -/
noncomputable def schmidtMeasurePure (ψ : Vec ι) : ℝ :=
  Real.logb 2 (tensorRank ψ)

/-- Eq. (2.132): `σ = Σ_j p_j |φ_j⟩⟨φ_j|` is a decomposition of `σ` into finitely many pure
states, with weights `p_j ∈ [0,1]` summing to one. -/
def IsPureDecomp (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι) : Prop :=
  (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ (∀ j, IsUnitVec (φ j)) ∧
    σ = ∑ j, (p j : ℂ) • proj (φ j)

/-- Eq. (2.131): the Schmidt measure of a state `σ`, the convex roof
`E_S(σ) = inf Σ_j p_j E_S(|φ_j⟩⟨φ_j|)` over all finite pure-state decompositions (2.132) of `σ`.
(The value set is nonempty for every state and bounded below by `0`; on a matrix that is not
a state it is empty and the value is `0`, which no statement uses.) -/
noncomputable def schmidtMeasure (σ : Op ι) : ℝ :=
  sInf {e : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec ι),
    IsPureDecomp σ p φ ∧ e = ∑ j, p j * schmidtMeasurePure (φ j)}

/-- Eq. (2.133): `σ` is fully separable, a convex combination of pure product states
`|ψ^{(i)}⟩⟨ψ^{(i)}|_{A_1} ⊗ … ⊗ |φ^{(i)}⟩⟨φ^{(i)}|_{A_N}`. -/
def IsFullySeparable (σ : Op ι) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec ι),
    IsPureDecomp σ p φ ∧ ∀ j, IsProductVec (φ j)

open Classical in
/-- The operator `A` acting on party `k`'s factor `H_{A_k}`, tensored with the identity on all
other parties: `⟨x|A ⊗ 1|y⟩ = ⟨x_k|A|y_k⟩` if `x_l = y_l` for all `l ≠ k`, else `0`. -/
noncomputable def localOp (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) : Op ι :=
  fun x y => if ∀ l, l ≠ k → x l = y l then A (x k) (y k) else 0

/-- A local generalized measurement on `H_{A_k}` (Eqs. (2.2), (2.136)): outcomes `i`, each with
Kraus operators `A i j`, `Σ_{i,j} (A i j)† (A i j) = 1`. -/
def IsLocalMeasurement {k : Fin N} {K J : ℕ} (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) :
    Prop :=
  ∑ i, ∑ j, (A i j)ᴴ * A i j = 1

/-- The probability `p_i = tr[Σ_j (A_{ij} ⊗ 1) σ (A_{ij} ⊗ 1)†]` of outcome `i` of the local
measurement `A` of party `k`. -/
noncomputable def outcomeProb (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (σ : Op ι) (i : Fin K) : ℝ :=
  (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ).trace.re

/-- The post-measurement state `σ_i = Σ_j (A_{ij} ⊗ 1) σ (A_{ij} ⊗ 1)† / p_i` of outcome `i`
(the zero matrix when `p_i = 0`; every statement weights it by `p_i`). -/
noncomputable def postState (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (σ : Op ι) (i : Fin K) : Op ι :=
  ((outcomeProb k A σ i : ℂ)⁻¹) • ∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ

/-- An **entanglement monotone** on `H = H_{A_1} ⊗ … ⊗ H_{A_N}` (conditions (i)-(iii), p. 45,
Eqs. (2.133)-(2.134); p. 21, Eqs. (2.1)-(2.3)):
(i) `E(σ) ≥ 0` for every state, and `E(σ) = 0` for every fully separable state;
(ii) `E(Σ_i p_i σ_i) ≤ Σ_i p_i E(σ_i)` for states `σ_i` and weights `p_i ∈ [0,1]`, `Σ p_i = 1`;
(iii) for every party `k`, every state `σ` and every (partly selective) local generalized
measurement of party `k` with outcome probabilities `p_i` and final states `σ_i`,
`E(σ) ≥ Σ_i p_i E(σ_i)`. -/
def IsEntanglementMonotone (E : Op ι → ℝ) : Prop :=
  (∀ σ : Op ι, IsDensity σ → 0 ≤ E σ) ∧
  (∀ σ : Op ι, IsFullySeparable σ → E σ = 0) ∧
  (∀ (n : ℕ) (p : Fin n → ℝ) (σ : Fin n → Op ι), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      (∀ i, IsDensity (σ i)) → E (∑ i, (p i : ℂ) • σ i) ≤ ∑ i, p i * E (σ i)) ∧
  (∀ (k : Fin N) (K J : ℕ) (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ),
      IsLocalMeasurement A → ∀ σ : Op ι, IsDensity σ →
        ∑ i, outcomeProb k A σ i * E (postState k A σ i) ≤ E σ)

end EisertEntQIT.SchmidtMeasure


