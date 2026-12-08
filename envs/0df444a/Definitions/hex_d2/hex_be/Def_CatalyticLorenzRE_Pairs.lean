-- Prove2me | Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
-- name    : CatalyticLorenzRE_Pairs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:53.625814+00:00
-- url     : https://prove2.me/theorems/d2beed53-4225-5094-a5cc-ad72277e8cb2
-- title:
--   State pairs, classical pairs, guessing probability (1), Lorenz order (2), hockey-stick curves (5), (12), catalytic order (Definition 5), relative majorization
-- statement:
--   Standing objects (pp. 1-5, 16, 21).
--
--   * A finite-dimensional system is $\mathbb C^\iota$ for a finite index type $\iota$; a `Pair` is $(\iota,\rho,\sigma)$. `IsState`: $\rho,\sigma$ are density matrices; `IsQ`: in addition $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ (ranges), the standing assumption of p. 3.
--   * $A\otimes C=(\rho\otimes\tau,\sigma\otimes\omega)$ (Kronecker product); the block direct sum $((1-t)\rho_0\oplus t\rho_1,(1-t)\sigma_0\oplus t\sigma_1)$ of (D.21); a pair is classical if both matrices are diagonal.
--   * $h_A(\gamma)=\operatorname{Tr}(\rho-\gamma\sigma)_+$ (5); $P^{(t)}_{\rm guess}(A)=\max_{0\le\Lambda\le I}t\operatorname{Tr}[\Lambda\rho]+(1-t)\operatorname{Tr}[(I-\Lambda)\sigma]$ (1); $A\succ_L B$ iff $P^{(t)}_{\rm guess}(A)\ge P^{(t)}_{\rm guess}(B)$ for all $t\in[0,1]$ (2).
--   * $A\succ^*_L B$ iff some finite-dimensional $C=(\tau,\omega)$ with $\operatorname{supp}\tau\subseteq\operatorname{supp}\omega$ gives $A\otimes C\succ_L B\otimes C$ (Definition 5). Full-rank qubit pairs: positive definite $2\times2$ states.
--   * $A\succ B$ (relative majorization): a quantum channel, written by a finite Kraus family $\sum_iK_i^\dagger K_i=I$, maps $\rho\mapsto\rho'$, $\sigma\mapsto\sigma'$.
--   * Classical pairs $X=(p,q)$ on $\{1,\dots,n\}$: finite classical (`IsFin`) means $p,q\in\mathrm{Prob}(n)$, $\operatorname{supp}p\subseteq\operatorname{supp}q$; $L_R=\{(p,q):p\le Rq\}$ (13); $h_X(\gamma)=\sum_x(p_x-\gamma q_x)_+$ (12); the diagonal embedding; the product pair $X\otimes Y$; the trivial pair $(1,1)$; $X_t=((1,0),(t,1-t))$ (C.4); classical relative majorization by a column-stochastic matrix.
--   * $\|f\|_\infty=\sup_{\gamma\ge0}|f(\gamma)|$ (9), the predicate $\|f-g\|_\infty\le\delta$, and uniform convergence on $[0,\infty)$.
--
--   **Formalization Note** A channel is given by Kraus operators (Choi–Kraus: every CPTP map between matrix algebras has a finite Kraus representation). $P_{\rm guess}$ is the real supremum over the effect set (nonempty, bounded for states, attained by compactness). The positive part uses the continuous functional calculus.
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, (1)-(2), pp. 1-2; (5), Section II, p. 3; (12)-(13), p. 4; Definition 5, (25), p. 5; (C.4), p. 16; (D.21), p. 21

import Mathlib

open Matrix
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-!
# State pairs, classical pairs, guessing probability, Lorenz and relative majorization

Gour, *A Single Physical Principle Determines Quantum Relative Entropy*, arXiv:2607.01712v4,
eqs. (1)-(2) pp. 1-2, (5) and Section II p. 3, (12)-(13) p. 4, Definition 5 p. 5, (C.4) p. 16,
(D.21) p. 21.

* A finite-dimensional system is `ℂ^ι` for a finite index type `ι` (every finite dimension
  `d ⩾ 1` occurs as `ι = Fin d`). A `Pair` is raw data `(ι, ρ, σ)`; `Pair.IsState` says that both
  matrices are density matrices (positive semidefinite, trace one); `Pair.IsQ` adds the standing
  support condition `supp ρ ⊆ supp σ` (p. 3), with `supp` the range of the matrix.
* `A.tensor C = (ρ ⊗ τ, σ ⊗ ω)` (Kronecker product on `ι × κ`); `Pair.directSum t A₀ A₁` is the
  block direct sum `((1-t)ρ₀ ⊕ tρ₁, (1-t)σ₀ ⊕ tσ₁)` of (D.21).
* `A.hockey γ = Tr (ρ - γσ)₊` (eq. (5)), the positive part by functional calculus.
* `Pair.pguess t A = max_{0 ⩽ Λ ⩽ I} t Tr[Λρ] + (1-t) Tr[(I-Λ)σ]` (eq. (1)), and
  `LorenzGE A B` is `A ≻_L B` of (2): `P^(t)_guess(A) ⩾ P^(t)_guess(B)` for every `t ∈ [0,1]`.
* `CatLorenzGE A B` is `A ≻*_L B` (Definition 5): some finite-dimensional catalyst pair `C` with
  `supp τ ⊆ supp ω` gives `A ⊗ C ≻_L B ⊗ C`.
* `RelMaj A B` is quantum relative majorization `A ≻ B`: a quantum channel (CPTP map, given by a
  finite Kraus family, possibly changing the dimension) maps `ρ ↦ ρ'` and `σ ↦ σ'`.
* A classical pair `X = (p, q)` (`CPair`) is a pair of real vectors on `Fin n`; `X.IsFin` says
  `p, q ∈ Prob(n)` and `supp p ⊆ supp q` ("finite classical", p. 4); `X.InLR R` is membership in
  `L_R` (13); `X.curve` is `h_X(γ) = ∑ₓ (pₓ - γqₓ)₊` (12); `X.toPair` is the diagonal embedding
  `(diag p, diag q)`; `X.tensor Y` is the product pair `(p ⊗ q', ...)` on `Fin (n m)`.
* `ClassRelMaj X Y`: classical relative majorization by a column-stochastic matrix.
* `supNorm f = sup_{γ ⩾ 0} |f γ|` (eq. (9)) for bounded `f`; `UnifClose f g δ` says
  `|f γ - g γ| ⩽ δ` for all `γ ⩾ 0`.
-/

/-- A density matrix: positive semidefinite with unit trace. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- `supp ρ ⊆ supp σ`: the range (support) of `ρ` is contained in the range of `σ`. -/
def SuppLE {ι : Type*} [Fintype ι] (ρ σ : Matrix ι ι ℂ) : Prop :=
  LinearMap.range ρ.mulVecLin ≤ LinearMap.range σ.mulVecLin

/-- A pair of operators `(ρ, σ)` on a finite-dimensional system `ℂ^ι`. -/
structure Pair where
  /-- the index type of the system (`ι = Fin d` for dimension `d`) -/
  ι : Type
  [instFintype : Fintype ι]
  [instDecEq : DecidableEq ι]
  /-- the first state -/
  ρ : Matrix ι ι ℂ
  /-- the second state -/
  σ : Matrix ι ι ℂ

attribute [instance] Pair.instFintype Pair.instDecEq

namespace Pair

/-- Both operators are density matrices (a pair of states; no support condition). -/
def IsState (A : Pair) : Prop := IsDensity A.ρ ∧ IsDensity A.σ

/-- A pair of states with `supp ρ ⊆ supp σ` (the standing assumption of p. 3). -/
def IsQ (A : Pair) : Prop := A.IsState ∧ SuppLE A.ρ A.σ

/-- The tensor product `A ⊗ C = (ρ ⊗ τ, σ ⊗ ω)` (Kronecker product). -/
def tensor (A C : Pair) : Pair :=
  ⟨A.ι × C.ι, kroneckerMap (· * ·) A.ρ C.ρ, kroneckerMap (· * ·) A.σ C.σ⟩

/-- The block direct sum with common weights, (D.21):
`((1-t)ρ₀ ⊕ tρ₁, (1-t)σ₀ ⊕ tσ₁)`. -/
def directSum (t : ℝ) (A₀ A₁ : Pair) : Pair :=
  ⟨A₀.ι ⊕ A₁.ι, fromBlocks (((1 - t : ℝ) : ℂ) • A₀.ρ) 0 0 ((t : ℂ) • A₁.ρ),
    fromBlocks (((1 - t : ℝ) : ℂ) • A₀.σ) 0 0 ((t : ℂ) • A₁.σ)⟩

/-- A classical pair: both operators are diagonal in the standard basis. -/
def IsClassical (A : Pair) : Prop := A.ρ.IsDiag ∧ A.σ.IsDiag

/-- The hockey-stick curve `h_A(γ) = E_γ(ρ‖σ) = Tr (ρ - γσ)₊`, eq. (5). -/
noncomputable def hockey (A : Pair) (γ : ℝ) : ℝ :=
  (cfc (fun x : ℝ => max x 0) (A.ρ - (γ : ℂ) • A.σ)).trace.re

/-- An effect: `0 ⩽ Λ ⩽ I`. -/
def IsEffect {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : Matrix ι ι ℂ) : Prop :=
  Λ.PosSemidef ∧ (1 - Λ).PosSemidef

/-- The optimal guessing probability of the `t`-game, eq. (1):
`P^(t)_guess(ρ,σ) = max_{0 ⩽ Λ ⩽ I} t Tr[Λρ] + (1-t) Tr[(I-Λ)σ]` (the supremum over effects; it is
attained, the effect set being compact). -/
noncomputable def pguess (t : ℝ) (A : Pair) : ℝ :=
  sSup {v : ℝ | ∃ Λ : Matrix A.ι A.ι ℂ, IsEffect Λ ∧
    v = t * (Λ * A.ρ).trace.re + (1 - t) * ((1 - Λ) * A.σ).trace.re}

end Pair

/-- Quantum Lorenz majorization `A ≻_L B`, eq. (2): `P^(t)_guess(A) ⩾ P^(t)_guess(B)` for every
`t ∈ [0,1]` (each side with its own optimal effect; the dimensions may differ). -/
def LorenzGE (A B : Pair) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, B.pguess t ≤ A.pguess t

/-- Catalytic Lorenz majorization `A ≻*_L B` (Definition 5): some finite-dimensional pair
`C = (τ, ω)` with `supp τ ⊆ supp ω` satisfies `A ⊗ C ≻_L B ⊗ C`. -/
def CatLorenzGE (A B : Pair) : Prop :=
  ∃ C : Pair, C.IsQ ∧ LorenzGE (A.tensor C) (B.tensor C)

/-- The qubit pair `(τ, ω)` on `ℂ²`. -/
def qubitPair (τ ω : Matrix (Fin 2) (Fin 2) ℂ) : Pair := ⟨Fin 2, τ, ω⟩

/-- `(τ, ω)` is a pair of full-rank qubit states (positive definite, trace one). -/
def IsFullRankQubit (τ ω : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  τ.PosDef ∧ τ.trace = 1 ∧ ω.PosDef ∧ ω.trace = 1

/-- Quantum relative majorization `A ≻ B` (p. 1): a quantum channel `E` (a completely positive
trace-preserving map from operators on `ℂ^{A.ι}` to operators on `ℂ^{B.ι}`, written through a
finite Kraus family `E(X) = ∑ᵢ Kᵢ X Kᵢ†`, `∑ᵢ Kᵢ†Kᵢ = I`) with `E(ρ) = ρ'` and `E(σ) = σ'`. -/
def RelMaj (A B : Pair) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix B.ι A.ι ℂ),
    ∑ i, (K i)ᴴ * K i = 1 ∧ ∑ i, K i * A.ρ * (K i)ᴴ = B.ρ ∧ ∑ i, K i * A.σ * (K i)ᴴ = B.σ

/-- A probability vector on `Fin n`. -/
def IsProb {n : ℕ} (p : Fin n → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The uniform distribution `u_n = (1/n, …, 1/n)`. -/
noncomputable def unif (n : ℕ) : Fin n → ℝ := fun _ => 1 / (n : ℝ)

/-- A classical pair `X = (p, q)` of real vectors on an alphabet of size `n`. -/
structure CPair where
  /-- alphabet size -/
  n : ℕ
  /-- first distribution -/
  p : Fin n → ℝ
  /-- second (reference) distribution -/
  q : Fin n → ℝ

namespace CPair

/-- A finite classical pair: `p, q ∈ Prob(n)` and `supp p ⊆ supp q` (p. 4). -/
def IsFin (X : CPair) : Prop := IsProb X.p ∧ IsProb X.q ∧ ∀ i, X.q i = 0 → X.p i = 0

/-- Membership in `L_R = {(p,q) : p, q ∈ Prob(d), d ∈ ℕ, p ⩽ R q}`, eq. (13). -/
def InLR (R : ℝ) (X : CPair) : Prop := IsProb X.p ∧ IsProb X.q ∧ ∀ i, X.p i ≤ R * X.q i

/-- The classical hockey-stick curve `h_X(γ) = ∑ₓ (pₓ - γ qₓ)₊`, eq. (12). -/
def curve (X : CPair) (γ : ℝ) : ℝ := ∑ i, max (X.p i - γ * X.q i) 0

/-- The diagonal embedding `(diag p, diag q)` of a classical pair. -/
noncomputable def toPair (X : CPair) : Pair :=
  ⟨Fin X.n, diagonal (fun i => (X.p i : ℂ)), diagonal (fun i => (X.q i : ℂ))⟩

/-- The product pair `X ⊗ Y = (p ⊗ p', q ⊗ q')`, indexed by `Fin (n m) ≃ Fin n × Fin m`. -/
def tensor (X Y : CPair) : CPair :=
  ⟨X.n * Y.n, fun i => X.p (finProdFinEquiv.symm i).1 * Y.p (finProdFinEquiv.symm i).2,
    fun i => X.q (finProdFinEquiv.symm i).1 * Y.q (finProdFinEquiv.symm i).2⟩

/-- The trivial one-outcome pair `(1, 1)`. -/
def one : CPair := ⟨1, fun _ => 1, fun _ => 1⟩

/-- The elementary binary pair `X_t = ((1,0), (t,1-t))`, (C.4). -/
def binary (t : ℝ) : CPair := ⟨2, ![1, 0], ![t, 1 - t]⟩

end CPair

/-- The pair `(1, 1)` of the one-dimensional system (p. 5). -/
noncomputable def unitPair : Pair := CPair.one.toPair

/-- Classical relative majorization `X ≻ Y`: a column-stochastic matrix `M` (possibly changing the
alphabet) with `M p = p'` and `M q = q'`. -/
def ClassRelMaj (X Y : CPair) : Prop :=
  ∃ M : Matrix (Fin Y.n) (Fin X.n) ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j = 1) ∧
    M *ᵥ X.p = Y.p ∧ M *ᵥ X.q = Y.q

/-- The uniform norm `‖f‖∞ = sup_{γ ⩾ 0} |f(γ)|`, eq. (9) (used for bounded `f`). -/
noncomputable def supNorm (f : ℝ → ℝ) : ℝ := ⨆ γ : Set.Ici (0 : ℝ), |f γ|

/-- `|f(γ) - g(γ)| ⩽ δ` for every `γ ⩾ 0`, i.e. `‖f - g‖∞ ⩽ δ`. -/
def UnifClose (f g : ℝ → ℝ) (δ : ℝ) : Prop := ∀ γ : ℝ, 0 ≤ γ → |f γ - g γ| ≤ δ

/-- Uniform convergence on `[0, ∞)`: `‖fₙ - g‖∞ → 0`. -/
def UnifConv (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, UnifClose (f n) g ε

end CatalyticLorenzRE


