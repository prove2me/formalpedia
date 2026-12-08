-- Prove2me | Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
-- name    : OneHalfDeFinetti_Symmetry
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:08.758688+00:00
-- url     : https://prove2.me/theorems/28834765-8b81-53d8-bc3f-21a3e0d23de4
-- title:
--   Permutation unitaries, (Bose-)symmetric states, half trace distance, $\operatorname{tr}_{n-k}$ relative to $H_A$, and $\mathcal P^k(H_A,\mathbb C^d)$
-- statement:
--   Operators on $(\mathbb C^\iota)^{\otimes n}$ are matrices indexed by $x=(x_1,\dots,x_n)$, $x_s\in\iota$ the basis label of site $s$.
--
--   - $\operatorname{tdist}(X,Y)=\|X-Y\|=\tfrac12\operatorname{tr}|X-Y|$, the paper's trace distance (p. 2): one half of the published trace norm.
--   - $\operatorname{ketbra} v=|v\rangle\langle v|$.
--   - The permutation unitary of Eq. (7), $\pi|e_{i_1}\rangle\otimes\cdots\otimes|e_{i_n}\rangle=|e_{i_{\pi^{-1}(1)}}\rangle\otimes\cdots\otimes|e_{i_{\pi^{-1}(n)}}\rangle$: $(\pi)_{x,y}=1$ if $x=y\circ\pi^{-1}$ and $0$ otherwise.
--   - $\Psi\in\operatorname{Sym}^n$: $\Psi(x\circ\pi)=\Psi(x)$ for all $\pi,x$ (equivalently $\pi\Psi=\Psi$).
--   - $\xi$ is **permutation-invariant** if $\pi\xi\pi^\dagger=\xi$, **Bose-symmetric** if $\pi\xi=\xi$, for all $\pi\in S_n$ (p. 4); relative to $H_A$ (p. 5-6): $(1_A\otimes\pi)\xi(1_A\otimes\pi)^\dagger=\xi$, resp. $(1_A\otimes\pi)\xi=\xi$.
--   - $\operatorname{antiProj}=\frac1{n!}\sum_\pi\operatorname{sign}(\pi)\,\pi$, the projector onto $\wedge^n(\mathbb C^\iota)$.
--   - $\operatorname{marginalA}_t\,\xi=\operatorname{tr}_{n-t}\xi$ on $H_A\otimes(\mathbb C^\iota)^{\otimes N}$, keeping $H_A$ and the first $t$ sites (used for $t\le N$).
--   - $\mathcal P^k(H_A,\mathbb C^\iota)=\operatorname{conv}\{\omega\otimes\sigma^{\otimes k}\}$, $\omega,\sigma$ states (Definition II.6′).
--   - $\operatorname{kronSites}(A,B)=A\otimes B$ with $A$ on the first $k$ and $B$ on the last $m$ of $k+m$ sites.
--
--   **Formalization Note** Definition II.6′ uses probability measures and a family $\{\xi^A_\sigma\}$; the convex hull is the same set (a finite combination is the integral against a finitely supported measure, and the compact generating set's convex hull contains every barycentre). The Bose condition relative to $H_A$ is printed $(1_A\otimes\pi)\xi^{An}=\xi^n$; the right side is read as $\xi^{An}$ (the two printed sides act on different spaces).
-- source:
--   arXiv:quant-ph/0602130v4, §II.A p. 2, §II.B p. 4 (Eq. (7)), §II.D pp. 5-6 (Definition II.6′)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexConjugate

/-!
# Permutation symmetry, half trace distance, marginals and `P^k(H_A, ℂ^d)`

Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*,
arXiv:quant-ph/0602130v4, §II.A (p. 2: the norm `‖A‖ = ½ tr|A|`), §II.B (p. 4: Eq. (7), permutation-invariant
and Bose-symmetric states, the symmetric subspace), §II.D (pp. 5-6: symmetry relative to `H_A`,
Definition II.6′).

Operators on `(ℂ^ι)^{⊗n}` are matrices indexed by tensor indices `Fin n → ι` (the published
`ArgmaxDeFinetti.Supplement` convention); site `s` of the index `x` carries the basis label `x s`.
States are the published `WildeQIT.IsDensityOperator` (positive semidefinite, trace one).
-/

noncomputable section

namespace OneHalfDeFinetti

/-- The paper's trace distance `‖X − Y‖ = ½ tr|X − Y|` (p. 2: "the trace norm `‖A‖ := ½ tr|A|`"), i.e. one half of
the published (unhalved) trace norm `WildeQIT.traceNorm`. -/
def tdist {m : Type} [Fintype m] [DecidableEq m] (X Y : Matrix m m ℂ) : ℝ :=
  (1 / 2 : ℝ) * WildeQIT.traceNorm (X - Y)

/-- The rank-one operator `|v⟩⟨v|`. -/
def ketbra {m : Type} (v : m → ℂ) : Matrix m m ℂ :=
  Matrix.vecMulVec v (star v)

/-- The unitary `π` on `(ℂ^ι)^{⊗n}` of Eq. (7), p. 4:
`π |e_{i₁}⟩ ⊗ ⋯ ⊗ |e_{iₙ}⟩ = |e_{i_{π⁻¹(1)}}⟩ ⊗ ⋯ ⊗ |e_{i_{π⁻¹(n)}}⟩`. As a matrix, the column of the basis vector
`y` has its single entry `1` in the row `y ∘ π⁻¹`. -/
def permOp {ι : Type} [DecidableEq ι] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun x y => if x = y ∘ π.symm then 1 else 0

/-- A vector `Ψ ∈ (ℂ^ι)^{⊗n}` lies in the symmetric subspace `Sym^n(ℂ^ι)`: `π Ψ = Ψ` for every `π ∈ S_n`, which in
coordinates is `Ψ (x ∘ π) = Ψ x` for every index `x` (p. 3-4). -/
def IsSymVec {ι : Type} {n : ℕ} (Ψ : (Fin n → ι) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → ι), Ψ (x ∘ π) = Ψ x

/-- `ξ` is permutation-invariant (symmetric): `π ξ π† = ξ` for every `π ∈ S_n` (p. 4). -/
def IsPermInvariant {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (ξ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin n), permOp π * ξ * (permOp π)ᴴ = ξ

/-- `ξ` is Bose-symmetric: `π ξ = ξ` for every `π ∈ S_n` (p. 4). -/
def IsBoseSymmetric {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (ξ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin n), permOp π * ξ = ξ

/-- `ξ` on `H_A ⊗ (ℂ^ι)^{⊗n}` is permutation-invariant relative to `H_A`:
`(1_A ⊗ π) ξ (1_A ⊗ π†) = ξ` for every `π ∈ S_n` (p. 5). -/
def IsPermInvariantRel {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (ξ : Matrix (α × (Fin n → ι)) (α × (Fin n → ι)) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin n),
    ((1 : Matrix α α ℂ) ⊗ₖ permOp π) * ξ * ((1 : Matrix α α ℂ) ⊗ₖ permOp π)ᴴ = ξ

/-- `ξ` on `H_A ⊗ (ℂ^ι)^{⊗n}` is Bose-symmetric relative to `H_A`: `(1_A ⊗ π) ξ = ξ` for every `π ∈ S_n` (p. 6).

**Formalization Note** The paper prints `(1_A ⊗ π) ξ^{An} = ξ^n`, whose two sides act on different spaces; the
right-hand side is read as `ξ^{An}` (the relative analogue of `π ξ^n = ξ^n`, p. 4). -/
def IsBoseSymmetricRel {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (ξ : Matrix (α × (Fin n → ι)) (α × (Fin n → ι)) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin n), ((1 : Matrix α α ℂ) ⊗ₖ permOp π) * ξ = ξ

/-- The projector `(1/n!) ∑_π sign(π) π` onto the antisymmetric subspace `∧^n(ℂ^ι)` (p. 5, Example II.9). -/
def antiProj (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n), (((Equiv.Perm.sign π : ℤ) : ℂ)) • permOp π

/-- The partial trace `tr_{n−t}` on `H_A ⊗ (ℂ^ι)^{⊗N}` that keeps `H_A` and the first `t` sites (§II.D, p. 6:
`ξ^{Ak} := tr_{n−k}(ξ^{An})`). It uses the published `joinIdx` of `ArgmaxDeFinetti.Supplement.marginal`, so that
for a one-point `α` it is that marginal.

**Formalization Note** Every statement using it assumes `t ≤ N`, where `(a, c) ↦ joinIdx a c` is a bijection
`(Fin t → ι) × (Fin (N − t) → ι) ≃ (Fin N → ι)` and this is the partial trace. -/
def marginalA {α ι : Type} [Fintype ι] {N : ℕ} (t : ℕ) (ξ : Matrix (α × (Fin N → ι)) (α × (Fin N → ι)) ℂ) :
    Matrix (α × (Fin t → ι)) (α × (Fin t → ι)) ℂ :=
  fun p q => ∑ c : Fin (N - t) → ι,
    ξ (p.1, ArgmaxDeFinetti.Supplement.joinIdx p.2 c) (q.1, ArgmaxDeFinetti.Supplement.joinIdx q.2 c)

/-- `P^k(H_A, ℂ^ι)` (Definition II.6′, p. 6): states `∫ ξ^A_σ ⊗ σ^{⊗k} dm(σ)` on `H_A ⊗ (ℂ^ι)^{⊗k}`, encoded as the
convex hull of `{ω ⊗ σ^{⊗k} : ω a state on H_A, σ a state on ℂ^ι}`.

**Formalization Note** The two descriptions give the same set: a finite combination `∑ pᵢ ωᵢ ⊗ σᵢ^{⊗k}` is
`∫ ξ^A_σ ⊗ σ^{⊗k} dm` with `m = ∑ pᵢ δ_{σᵢ}` and `ξ^A_σ` the `p`-weighted average of the `ωᵢ` with `σᵢ = σ`;
conversely the barycentre of a probability measure on the compact set `{ω ⊗ σ^{⊗k}}` lies in its convex hull,
which is compact in finite dimension (Carathéodory). -/
def PkRel (α ι : Type) [Fintype α] [Fintype ι] (k : ℕ) :
    Set (Matrix (α × (Fin k → ι)) (α × (Fin k → ι)) ℂ) :=
  convexHull ℝ {τ | ∃ (ω : Matrix α α ℂ) (σ : Matrix ι ι ℂ), WildeQIT.IsDensityOperator ω ∧
    WildeQIT.IsDensityOperator σ ∧ τ = ω ⊗ₖ ArgmaxDeFinetti.Supplement.kronPow σ k}

/-- The tensor product `A ⊗ B` of an operator `A` on the first `k` sites and an operator `B` on the last `m` sites
of `(ℂ^ι)^{⊗(k+m)}` (used for `P_µ ⊗ P_ν` in Lemma III.3, p. 8, with `n = k + m`). -/
def kronSites {ι : Type} {k m : ℕ} (A : Matrix (Fin k → ι) (Fin k → ι) ℂ)
    (B : Matrix (Fin m → ι) (Fin m → ι) ℂ) : Matrix (Fin (k + m) → ι) (Fin (k + m) → ι) ℂ :=
  fun x y => A (x ∘ Fin.castAdd m) (y ∘ Fin.castAdd m) * B (x ∘ Fin.natAdd k) (y ∘ Fin.natAdd k)

end OneHalfDeFinetti


