-- Prove2me | Definitions.hex_b3.hex_c2.Def_RightEntanglement_Games
-- name    : RightEntanglement_Games
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:57.897983+00:00
-- url     : https://prove2.me/theorems/b3c290f9-b6e9-56f4-9545-94c8079916df
-- title:
--   Two-player games, finite-dimensional strategies, Schmidt data, $\omega^*$, $\omega_{\mathrm{ME}}$ and parallel repetition
-- statement:
--   A **two-player nonlocal game** $G=(X,Y,A,B,\pi,V)$ has finite question sets $X$ (Alice), $Y$ (Bob), finite answer sets $A$, $B$, a question distribution $\pi(x,y)$ and a verification predicate $V(a,b\mid x,y)\in\{0,1\}$ (1 = win). $G$ is **valid** if $\pi(x,y)>0$ for all $x,y$ and $\sum_{x,y}\pi(x,y)=1$ (Section 4.1).
--
--   A **POVM** on $\mathbb C^\iota$ is a family of positive semidefinite matrices summing to $I$; it is **projective** if every effect is idempotent.
--
--   A **finite-dimensional strategy** consists of local spaces $\mathbb C^{\iota_A}$, $\mathbb C^{\iota_B}$, a unit vector $\psi\in\mathbb C^{\iota_A}\otimes\mathbb C^{\iota_B}$ and POVMs $\{E^x_a\}_a$ (Alice), $\{F^y_b\}_b$ (Bob). Its winning probability is
--   $$\sum_{x,y}\pi(x,y)\sum_{a,b:\,V(a,b|x,y)=1}\langle\psi|E^x_a\otimes F^y_b|\psi\rangle .$$
--   For $\psi=\sum_{ij}\Psi_{ij}|i\rangle|j\rangle$ the reduced states are $\rho_A=\Psi\Psi^\dagger$, $\rho_B=\Psi^{T}\overline\Psi$, the **Schmidt rank** is $\operatorname{rank}\Psi$, and $\psi$ is **maximally entangled** if its nonzero Schmidt coefficients are all equal, i.e. $\rho_A^2=\operatorname{Tr}(\rho_A^2)\,\rho_A$ (the local dimension may exceed the Schmidt rank).
--
--   $\omega^*(G)$ is the supremum of the winning probability over all finite-dimensional strategies, and $\omega_{\mathrm{ME}}(G)$ the supremum over those whose shared state is maximally entangled.
--
--   $P$ is the **support projection** of a Hermitian matrix $\rho$ if $P$ is a Hermitian idempotent with $P\rho=\rho$ and $\ker\rho\subseteq\ker P$ (the orthogonal projection onto $\operatorname{range}\rho$).
--
--   The **$n$-fold parallel repetition** $G^{\otimes n}$ has questions $X^n$, $Y^n$, answers $A^n$, $B^n$, distribution $\prod_i\pi(x_i,y_i)$, and wins iff every coordinate wins.
--
--   **Formalization Note** Shared states are pure; a mixed state is purified with a finite ancilla, which changes no correlation. Bob's effects act on his physical factor, $E\otimes F$, with no transposition.
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Section 2.1, p. 6; Section 4.1, p. 13; Section 1.2, p. 6

import Mathlib

open scoped ComplexOrder Matrix Kronecker

namespace RightEntanglement

/-!
# Two-player nonlocal games, finite-dimensional strategies and their values

L. Mančinska, *The right entanglement for perfect nonlocality and zero-error communication*,
arXiv:2610.06512v1, Section 2.1 (p. 6), Section 4.1 (p. 13), Section 1.2 (p. 6).

* `Game X Y A B`: question sets `X` (Alice), `Y` (Bob), answer sets `A`, `B`, a question
  distribution `π x y` and a verification predicate `V x y a b` (`true` = win).
  `Game.Valid`: `π` has full support and total mass one (Section 4.1).
* `IsPOVM E`: positive semidefinite effects summing to the identity; `IsProjPOVM` adds `E a² = E a`.
* `Strategy ιA ιB X Y A B`: a finite-dimensional tensor-product strategy with a pure shared state
  `ψ ∈ ℂ^{ιA} ⊗ ℂ^{ιB}` (a unit vector, written as its coefficient function `ψ (i, j)`) and POVMs
  `E x` on Alice's factor, `F y` on Bob's factor.
* `corr ψ E F = ⟨ψ| E ⊗ F |ψ⟩` and `winProbOf G ψ E F = ∑_{x,y} π(x,y) ∑_{V(a,b|x,y)} ⟨ψ|E^x_a ⊗ F^y_b|ψ⟩`.
* `coeffMat ψ` (`Ψ`, `Ψ i j = ψ (i, j)`), `reducedA ψ = Ψ Ψ†` and `reducedB ψ = Ψᵀ Ψ̄`
  (the two reduced density matrices), `schmidtRank ψ = rank Ψ` (number of nonzero Schmidt
  coefficients).
* `IsMaxEntangled ψ`: all nonzero Schmidt coefficients are equal, expressed as
  `ρ_A² = Tr(ρ_A²) · ρ_A` (the nonzero eigenvalues of `ρ_A` are the squared Schmidt coefficients;
  the identity holds iff they are all equal). The local dimension may exceed the Schmidt rank.
* `entangledValue G = ω*(G)` and `meValue G = ω_ME(G)`: suprema of `winProb` over all
  finite-dimensional strategies (local spaces `ℂ^{dA}`, `ℂ^{dB}`), resp. over those with a maximally
  entangled state. Both sets are nonempty for nonempty answer sets and bounded by `1`.
* `IsSuppProj ρ P`: `P` is the orthogonal (support) projection onto the range of the Hermitian
  matrix `ρ` (`P` Hermitian idempotent, `Pρ = ρ`, `ker ρ ⊆ ker P`; this determines `P` uniquely).
* `parRep G n = G^{⊗n}`: the `n`-fold parallel repetition (questions and answers are `n`-tuples, the
  distribution is the product, one wins iff every coordinate wins).

**Formalization Note.** Shared states are pure: a mixed state is purified with a finite ancilla on
one side, which changes no correlation, so `ω*` and `ω_ME` are unchanged. Bob's effects enter
`corr` as they act on his physical factor (Kronecker product `E ⊗ F`), with no transposition.
-/

/-- A finite two-player nonlocal game `G = (X, Y, A, B, π, V)`. -/
structure Game (X Y A B : Type) where
  /-- The question distribution `π(x, y)`. -/
  π : X → Y → ℝ
  /-- The verification predicate `V(a, b | x, y)`; `true` means the answers win. -/
  V : X → Y → A → B → Bool

/-- The standing assumption of Section 4.1: `π` has full support and is a probability distribution. -/
def Game.Valid {X Y A B : Type} [Fintype X] [Fintype Y] (G : Game X Y A B) : Prop :=
  (∀ x y, 0 < G.π x y) ∧ ∑ x, ∑ y, G.π x y = 1

/-- A POVM on `ℂ^ι` with outcomes in `α`: positive semidefinite effects summing to `1`. -/
def IsPOVM {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (E : α → Matrix ι ι ℂ) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

/-- A projective measurement: a POVM whose effects are idempotent. -/
def IsProjPOVM {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (E : α → Matrix ι ι ℂ) :
    Prop :=
  IsPOVM E ∧ ∀ a, E a * E a = E a

/-- A unit vector of `ℂ^κ`. -/
def IsUnitVec {κ : Type*} [Fintype κ] (ψ : κ → ℂ) : Prop :=
  ∑ k, ‖ψ k‖ ^ 2 = 1

/-- A finite-dimensional tensor-product strategy with a pure shared state: local spaces `ℂ^{ιA}`,
`ℂ^{ιB}`, a unit vector `ψ` of `ℂ^{ιA} ⊗ ℂ^{ιB}` and POVMs `E x` (Alice), `F y` (Bob). -/
structure Strategy (ιA ιB : Type) [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (X Y A B : Type) [Fintype A] [Fintype B] where
  ψ : ιA × ιB → ℂ
  ψ_unit : IsUnitVec ψ
  E : X → A → Matrix ιA ιA ℂ
  E_povm : ∀ x, IsPOVM (E x)
  F : Y → B → Matrix ιB ιB ℂ
  F_povm : ∀ y, IsPOVM (F y)

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- `p = ⟨ψ| E ⊗ F |ψ⟩` (real part; the value is real for positive `E`, `F`). -/
noncomputable def corr (ψ : ιA × ιB → ℂ) (E : Matrix ιA ιA ℂ) (F : Matrix ιB ιB ℂ) : ℝ :=
  (star ψ ⬝ᵥ ((E ⊗ₖ F) *ᵥ ψ)).re

/-- The winning probability `∑_{x,y} π(x,y) ∑_{a,b : V(a,b|x,y)} ⟨ψ|E^x_a ⊗ F^y_b|ψ⟩`. -/
noncomputable def winProbOf (G : Game X Y A B) (ψ : ιA × ιB → ℂ) (E : X → A → Matrix ιA ιA ℂ)
    (F : Y → B → Matrix ιB ιB ℂ) : ℝ :=
  ∑ x, ∑ y, G.π x y * ∑ a, ∑ b, if G.V x y a b then corr ψ (E x a) (F y b) else 0

/-- The winning probability of a strategy. -/
noncomputable def winProb (G : Game X Y A B) (S : Strategy ιA ιB X Y A B) : ℝ :=
  winProbOf G S.ψ S.E S.F

/-- The coefficient matrix `Ψ` of `ψ = ∑ Ψ_{ij} |i⟩|j⟩`. -/
def coeffMat (ψ : ιA × ιB → ℂ) : Matrix ιA ιB ℂ :=
  Matrix.of fun i j => ψ (i, j)

/-- Alice's reduced state `ρ_A = Tr_B |ψ⟩⟨ψ| = Ψ Ψ†`. -/
def reducedA (ψ : ιA × ιB → ℂ) : Matrix ιA ιA ℂ :=
  coeffMat ψ * (coeffMat ψ)ᴴ

/-- Bob's reduced state `ρ_B = Tr_A |ψ⟩⟨ψ| = Ψᵀ Ψ̄`. -/
def reducedB (ψ : ιA × ιB → ℂ) : Matrix ιB ιB ℂ :=
  (coeffMat ψ)ᵀ * (coeffMat ψ).map (starRingEnd ℂ)

/-- The Schmidt rank of `ψ`: the rank of its coefficient matrix. -/
noncomputable def schmidtRank (ψ : ιA × ιB → ℂ) : ℕ :=
  (coeffMat ψ).rank

/-- `ψ` is maximally entangled (on its Schmidt support): its nonzero Schmidt coefficients are all
equal, i.e. `ρ_A² = Tr(ρ_A²) ρ_A`. -/
def IsMaxEntangled (ψ : ιA × ιB → ℂ) : Prop :=
  reducedA ψ * reducedA ψ = (reducedA ψ * reducedA ψ).trace • reducedA ψ

/-- `ω*(G)`: the supremum of the winning probability over finite-dimensional strategies. -/
noncomputable def entangledValue (G : Game X Y A B) : ℝ :=
  sSup {p : ℝ | ∃ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B), winProb G S = p}

/-- `ω_ME(G)`: the same supremum over strategies whose shared state is maximally entangled. -/
noncomputable def meValue (G : Game X Y A B) : ℝ :=
  sSup {p : ℝ | ∃ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B),
    IsMaxEntangled S.ψ ∧ winProb G S = p}

/-- `P` is the support projection of the Hermitian matrix `ρ`: the orthogonal projection onto
`range ρ`. -/
def IsSuppProj {ι : Type*} [Fintype ι] (ρ P : Matrix ι ι ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P * ρ = ρ ∧ ∀ v : ι → ℂ, ρ *ᵥ v = 0 → P *ᵥ v = 0

/-- The `n`-fold parallel repetition `G^{⊗n}`. -/
def parRep (G : Game X Y A B) (n : ℕ) : Game (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) where
  π x y := ∏ i, G.π (x i) (y i)
  V x y a b := decide (∀ i, G.V (x i) (y i) (a i) (b i) = true)

end RightEntanglement


