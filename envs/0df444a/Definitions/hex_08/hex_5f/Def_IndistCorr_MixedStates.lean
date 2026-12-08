-- Prove2me | Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates
-- name    : IndistCorr_MixedStates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:28.211353+00:00
-- url     : https://prove2.me/theorems/085ffe18-0048-511a-a4a5-2efc281bfa48
-- title:
--   Mixed two-particle states: Slater classes $Sl_k$, edge states, bosonic Slater witnesses, optimality, $T_W$, partial transpose; symmetric $N$-qubit states
-- statement:
--   Mixed states of two indistinguishable particles (Sections 5-6, pp. 26-34).
--
--   States of two particles with single-particle space $\mathbb C^K$ are operators on $\mathbb C^K\otimes\mathbb C^K$ (first factor = Alice) supported on the antisymmetric (fermions) or symmetric (bosons) subspace; a pure state is a vector of that subspace, its Slater rank is that of its coefficient matrix ($\operatorname{rank}/2$ for fermions, $\operatorname{rank}$ for bosons).
--
--   - $Sl_k$ (Definitions 5.1, 5.1'): finite convex combinations $\sum_ip_i|\psi_i\rangle\langle\psi_i|$ of normalized pure states of Slater rank $\le k$ (fermionic `SlF`, bosonic `SlB`); the Slater number is the least such $k$. For bosons $Sl_1$ is the set of convex combinations of $|e,e\rangle\langle e,e|$.
--   - $|\psi_{<k}\rangle$: a normalized symmetric vector of Slater rank $<k$. A bosonic **$k$-edge state** (Definition 5.2'): a bosonic state $\delta$ with $\delta-\varepsilon|\psi_{<k}\rangle\langle\psi_{<k}|\not\ge0$ for every $\varepsilon>0$ and every $|\psi_{<k}\rangle$.
--   - A bosonic **Slater witness of class $k$** (Definition 5.3', $k\ge2$): a hermitian operator on $S(\mathbb C^K\otimes\mathbb C^K)$ with $\operatorname{Tr}(W\sigma)\ge0$ for all $\sigma\in Sl_{k-1}$ and $\operatorname{Tr}(W\rho)<0$ for some $\rho\in Sl_k$. $W$ detects $\rho$ iff $\operatorname{Tr}(W\rho)<0$; $W$ is **optimal** if no bosonic $k$-witness detects a strictly larger set of states (Sections 5.2.1, 6.2.1). The tangent set $T_W$ (88): normalized $|\psi_{<k}\rangle$ with $\langle\psi|W|\psi\rangle=0$.
--   - Range $R(X)$, kernel $K(\delta)$ inside the symmetric subspace, $1_s$ (identity of the symmetric subspace), $\langle\psi|X|\psi\rangle$, $|e,e\rangle$, the partial transpose with respect to Alice $\rho^{T_A}_{(i,j),(k,l)}=\rho_{(k,j),(i,l)}$, the inverse on the range (`pinvH`: eigenvalues $\lambda\ne0$ inverted, $0$ kept).
--   - Symmetric $N$-qubit states (Section 6.3): operators on $(\mathbb C^2)^{\otimes N}$ invariant under permutations of the factors on both sides; the partial transpose on the first qubit; $|e\rangle^{\otimes N}$; separable = finite convex combination of $|e\rangle^{\otimes N}\langle e|^{\otimes N}$.
--
--   **Formalization Note** "Tr$(W\sigma)\ge0$" is taken on the real part (the trace of a product of two hermitian operators is real). The real `sInf`/`sSup` used in Lemma 5.1' and Proposition 5.2' run over nonempty compact sets.
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Sections 5-6, pp. 26-34, Definitions 5.1, 5.1', 5.2', 5.3', Eqs. (78), (88)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic

/-!
# Mixed two-particle states: Slater number, edge states, Slater witnesses, PPT; symmetric qubits

K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, arXiv:quant-ph/0203060v1, Sections 5-6
(pp. 26-34): Definitions 5.1, 5.1', 5.2', 5.3', the witness parameters before Lemma 5.1 (p. 28),
finer / optimal witnesses and the tangent set (78), (88), partial transposes (Section 6.3).

**Encoding.** Mixed states of two particles with single-particle space `ℂ^K` are operators on
`ℂ^K ⊗ ℂ^K` (index `Fin K × Fin K`, first factor = "Alice") supported on the antisymmetric
(fermions) or symmetric (bosons) subspace; a pure two-particle state is a vector `ψ` of that
subspace, with coefficient matrix `ψᵢⱼ / √2` (first quantization
`f†ᵢ f†ⱼ|0⟩ ↦ (|ij⟩ − |ji⟩)/√2`, `b†ᵢ b†ⱼ|0⟩ ↦ (|ij⟩ + |ji⟩)/√2`). Its Slater rank is that of the
coefficient matrix (`rank/2` for fermions, `rank` for bosons; the factor `1/√2` does not change the
rank). An operator "acting in `S(ℂ^K⊗ℂ^K)`" is one supported on the symmetric subspace
(`IsSymOp`); its kernel `kerSym` is taken inside that subspace, and `symId K = 1_s` is the
identity of the symmetric subspace (the symmetrizer).

`N`-qubit states (Theorem 6.2) are operators on `(ℂ²)^{⊗N}`, index `Fin N → Fin 2`.
-/

noncomputable section

namespace IndistCorr

open Matrix
open scoped ComplexOrder

variable {K : ℕ}

/-! ### Vectors and operators on `ℂ^K ⊗ ℂ^K` -/

/-- A symmetric two-particle vector: `ψ(i,j) = ψ(j,i)`. -/
def IsSymVec (ψ : Fin K × Fin K → ℂ) : Prop := ∀ i j, ψ (i, j) = ψ (j, i)

/-- An antisymmetric two-particle vector: `ψ(i,j) = −ψ(j,i)`. -/
def IsAntisymVec (ψ : Fin K × Fin K → ℂ) : Prop := ∀ i j, ψ (i, j) = -ψ (j, i)

/-- An operator supported on the symmetric subspace (range and support in `S(ℂ^K⊗ℂ^K)`). -/
def IsSymOp (X : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) : Prop :=
  (∀ i j y, X (i, j) y = X (j, i) y) ∧ (∀ x i j, X x (i, j) = X x (j, i))

/-- An operator supported on the antisymmetric subspace. -/
def IsAntisymOp (X : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) : Prop :=
  (∀ i j y, X (i, j) y = -X (j, i) y) ∧ (∀ x i j, X x (i, j) = -X x (j, i))

/-- The matrix `(ψ(i,j))ᵢⱼ` of a two-particle vector (`√2 ×` the coefficient matrix). -/
def coeffMat (ψ : Fin K × Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i j => ψ (i, j)

/-- Bosonic Slater rank of a symmetric vector: the rank of its coefficient matrix. -/
def bosSlaterRankV (ψ : Fin K × Fin K → ℂ) : ℕ := (coeffMat ψ).rank

/-- Fermionic Slater rank of an antisymmetric vector: half the rank of its coefficient matrix. -/
def fermSlaterRankV (ψ : Fin K × Fin K → ℂ) : ℕ := (coeffMat ψ).rank / 2

/-- A bosonic mixed state on `S(ℂ^K⊗ℂ^K)`. -/
def IsBosonicState (ρ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) : Prop :=
  IsDensity ρ ∧ IsSymOp ρ

/-- A fermionic mixed state on `A(ℂ^K⊗ℂ^K)`. -/
def IsFermionicState (ρ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) : Prop :=
  IsDensity ρ ∧ IsAntisymOp ρ

/-- The fermionic class `Sl_k` (Definition 5.1, p. 26): density matrices `Σᵢ pᵢ|ψᵢ⟩⟨ψᵢ|`
(finite convex combination) of normalized antisymmetric vectors of Slater rank `≤ k`. -/
def SlF (K k : ℕ) : Set (Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) :=
  {ρ | ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Fin K × Fin K → ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, IsAntisymVec (φ i) ∧ IsUnitVec (φ i) ∧ fermSlaterRankV (φ i) ≤ k) ∧
    ρ = ∑ i, (p i : ℂ) • proj (φ i)}

/-- The bosonic class `Sl_k` (Definition 5.1', p. 30): density matrices `Σᵢ pᵢ|ψᵢ⟩⟨ψᵢ|` of
normalized symmetric vectors of Slater rank `≤ k`; `Sl_1` is the set of convex combinations of
`|e,e⟩⟨e,e|` (the separable symmetric states). -/
def SlB (K k : ℕ) : Set (Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) :=
  {ρ | ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Fin K × Fin K → ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, IsSymVec (φ i) ∧ IsUnitVec (φ i) ∧ bosSlaterRankV (φ i) ≤ k) ∧
    ρ = ∑ i, (p i : ℂ) • proj (φ i)}

/-- The bosonic Slater number (Definition 5.1'): the least `k` with `ρ ∈ Sl_k`. -/
def slaterNumberB (ρ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) : ℕ :=
  sInf {k : ℕ | ρ ∈ SlB K k}

/-- `|ψ_{<k}⟩`: a normalized symmetric vector of Slater rank `< k`. -/
def IsLtVecB (K k : ℕ) (ψ : Fin K × Fin K → ℂ) : Prop :=
  IsSymVec ψ ∧ IsUnitVec ψ ∧ bosSlaterRankV ψ < k

/-- A bosonic `k`-edge state (Definition 5.2'): a bosonic state `δ` such that
`δ − ε|ψ_{<k}⟩⟨ψ_{<k}|` is not positive for any `ε > 0` and any `|ψ_{<k}⟩`. -/
def IsEdgeB (K k : ℕ) (δ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) : Prop :=
  IsBosonicState δ ∧ ∀ ε : ℝ, 0 < ε → ∀ ψ, IsLtVecB K k ψ → ¬ (δ - (ε : ℂ) • proj ψ).PosSemidef

/-- A bosonic Slater witness of class `k` (Definition 5.3', `k ≥ 2`): a hermitian operator on
`S(ℂ^K⊗ℂ^K)` with `Tr(Wσ) ≥ 0` for all `σ ∈ Sl_{k−1}` and `Tr(Wρ) < 0` for some `ρ ∈ Sl_k`. -/
def IsWitnessB (K k : ℕ) (W : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) : Prop :=
  2 ≤ k ∧ W.IsHermitian ∧ IsSymOp W ∧ (∀ σ ∈ SlB K (k - 1), 0 ≤ (W * σ).trace.re) ∧
    ∃ ρ ∈ SlB K k, (W * ρ).trace.re < 0

/-- `W` detects the bosonic state `ρ`: `Tr(Wρ) < 0`. -/
def DetectsB (W ρ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) : Prop :=
  IsBosonicState ρ ∧ (W * ρ).trace.re < 0

/-- An optimal bosonic `k`-Slater witness (Sections 5.2.1, 6.2.1): a witness such that no bosonic
`k`-Slater witness is finer, i.e. detects a strictly larger set of states. -/
def IsOptimalWitnessB (K k : ℕ) (W : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) : Prop :=
  IsWitnessB K k W ∧
    ¬ ∃ W', IsWitnessB K k W' ∧ {ρ | DetectsB W ρ} ⊂ {ρ | DetectsB W' ρ}

/-- The tangent set `T_W` (88): normalized symmetric vectors of Slater rank `< k` with
`⟨ψ|W|ψ⟩ = 0`. -/
def tangentSetB (K k : ℕ) (W : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) :
    Set (Fin K × Fin K → ℂ) :=
  {ψ | IsLtVecB K k ψ ∧ star ψ ⬝ᵥ (W *ᵥ ψ) = 0}

/-- The range `R(X)`. -/
def rangeOp {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) : Set (ι → ℂ) := Set.range (X *ᵥ ·)

/-- The kernel `K(δ)` inside the symmetric subspace. -/
def kerSym (δ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) : Set (Fin K × Fin K → ℂ) :=
  {ψ | IsSymVec ψ ∧ δ *ᵥ ψ = 0}

/-- `1_s`, the identity of `S(ℂ^K⊗ℂ^K)` (the symmetrizer `(1 + SWAP)/2`). -/
def symId (K : ℕ) : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ := fun x y =>
  ((if x = y then 1 else 0) + (if x = y.swap then 1 else 0)) / 2

/-- The expectation value `⟨ψ|X|ψ⟩` (real part). -/
def expect {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (X *ᵥ ψ)).re

/-- The product vector `|e, e⟩ = e ⊗ e`. -/
def prodVec (e : Fin K → ℂ) : Fin K × Fin K → ℂ := fun x => e x.1 * e x.2

/-- The partial transpose with respect to the first factor (Alice):
`ρ^{T_A}_{(i,j),(k,l)} = ρ_{(k,j),(i,l)}`. -/
def partialTransposeA (ρ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) :
    Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ :=
  fun x y => ρ (y.1, x.2) (x.1, y.2)

/-- The inverse of a hermitian matrix on its range (Moore-Penrose inverse): eigenvalues `λ ≠ 0`
are inverted, eigenvalue `0` is kept (`0⁻¹ = 0`). -/
def pinvH {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if h : ρ.IsHermitian then h.cfc (fun x => x⁻¹) else 0

/-! ### Symmetric `N`-qubit states (Section 6.3) -/

/-- An operator on `(ℂ²)^{⊗N}` supported on the symmetric subspace `S(ℂ²⊗…⊗ℂ²)`: invariant under
every permutation of the tensor factors, on both sides. -/
def IsSymOpN {N : ℕ} (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), ∀ f g, ρ (f ∘ σ) g = ρ f g ∧ ρ f (g ∘ σ) = ρ f g

/-- The partial transpose of an `(n+1)`-qubit operator with respect to the first qubit (Alice). -/
def partialTransposeFirst {n : ℕ} (ρ : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ) :
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ :=
  fun f g => ρ (Function.update f 0 (g 0)) (Function.update g 0 (f 0))

/-- The product vector `|e⟩^{⊗N}`. -/
def tensorPow {N : ℕ} (e : Fin 2 → ℂ) : (Fin N → Fin 2) → ℂ := fun f => ∏ k, e (f k)

/-- `ρ` is separable as a symmetric `N`-qubit state: a finite convex combination of
`|e⟩^{⊗N}⟨e|^{⊗N}` with normalized `e`. -/
def IsSymSeparableN {N : ℕ} (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (e : Fin m → Fin 2 → ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsUnitVec (e i)) ∧
    ρ = ∑ i, (p i : ℂ) • proj (tensorPow (N := N) (e i))

end IndistCorr


