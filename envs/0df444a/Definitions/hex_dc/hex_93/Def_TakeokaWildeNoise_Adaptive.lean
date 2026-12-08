-- Prove2me | Definitions.hex_dc.hex_93.Def_TakeokaWildeNoise_Adaptive
-- name    : TakeokaWildeNoise_Adaptive
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:07.833757+00:00
-- url     : https://prove2.me/theorems/dc93336f-caaa-59e8-8493-62fe1d5cc2c8
-- title:
--   Environment-parametrized channels (2), POVMs, $M$-call adaptive strategies and their output law (1)
-- statement:
--   1. For a unitary $U:\ell^2(A)\otimes\ell^2(E)\to\ell^2(B)\otimes\ell^2(E')$ and an environment state $\theta$, the **environment-parametrized channel** is $\mathcal N(L)=\operatorname{Tr}_{E'}\{U(L\otimes\theta)U^\dagger\}$ (Eq. (2)).
--   2. A **POVM** on $\ell^2(I)$ with a countable outcome set $X$ is a family $\Lambda^x\ge0$ with every finite partial sum $\le I$ and $\sum_x\Lambda^x=I$ (entrywise).
--   3. An **adaptive strategy with $M=n+1$ calls** to a channel $A\to B$ consists of memory systems $R_0,\dots,R_n$ (arbitrary Hilbert spaces), an input state $\rho$ on $R_0\otimes A$, channels $\mathcal A^k:R_k\otimes B\to R_{k+1}\otimes A$ for $k<n$, and a POVM $\{\Lambda^{\hat x}\}$ on $R_n\otimes B$ (Fig. 1; the paper's $R_{k+1}$ is $R_k$ here).
--   4. With every call to the channel $\mathcal N$ acting on the $A$ factor only, the state after the last call is $(\mathcal N\circ\mathcal A^{n-1}\circ\cdots\circ\mathcal A^0\circ\mathcal N)(\rho)$, and the **output law** is the Born rule $p_{\hat X|X}(\hat x)=\operatorname{Tr}\{\Lambda^{\hat x}(\mathcal N\circ\mathcal A^{n-1}\circ\cdots\circ\mathcal A^0\circ\mathcal N)(\rho)\}$ (Eq. (1)).
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, pp. 1-2 (Eq. (1), Fig. 1), p. 2 (Eq. (2))

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_5b.hex_61.Def_TakeokaWildeNoise_Operators

/-!
# Environment-parametrized channels and adaptive strategies

Takeoka and Wilde, arXiv:1611.09165v1, pp. 1-2: the adaptive strategy and its Born-rule output
law, Eq. (1) and Fig. 1; p. 2: environment-parametrized channels, Eq. (2).

* `envChannel U θ`: `L ↦ Tr_{E'}[U (L ⊗ θ) U†]` (Eq. (2)) for an isometric isomorphism
  (unitary) `U : ℓ²(A × E) → ℓ²(B × E')` and an environment operator `θ` on `ℓ²(E)`.
* `POVM`: a family `{Λ^x}` of operators on `ℓ²(I)` indexed by a countable outcome type, with
  `Λ^x ≥ 0`, every finite partial sum `≤ I`, and `∑ₓ Λ^x = I` (entrywise, hence in the weak
  operator topology since the partial sums are monotone and bounded).
* `AdaptiveStrategy A B n`: an adaptive strategy making `M = n + 1` calls to a channel
  `A → B` (Fig. 1): memory systems `R₀, …, R_n` (arbitrary Hilbert spaces `ℓ²(Rₖ)`), an input
  state `ρ` on `R₀ ⊗ A`, interleaved channels `𝒜ᵏ : Rₖ ⊗ B → Rₖ₊₁ ⊗ A` (`k < n`), and a final
  POVM on `R_n ⊗ B`. (Indices are shifted by one with respect to the paper: `Rₖ` here is the
  paper's `R_{k+1}`.)
* `AdaptiveStrategy.stage S N k`: the state of `Rₖ ⊗ Bₖ` after the `(k+1)`-st channel call,
  `(N ∘ 𝒜^{k−1} ∘ ⋯ ∘ 𝒜⁰ ∘ N)(ρ)`, each `N` acting on the `A` factor only.
* `AdaptiveStrategy.law S N x = p_{X̂|X}(x)`: the Born rule (1),
  `Tr{Λ^x (N ∘ 𝒜^{n−1} ∘ ⋯ ∘ 𝒜⁰ ∘ N)(ρ)}`.
-/

noncomputable section

open scoped ENNReal ComplexConjugate
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State productCoeff)
open QAlgorithms.Papers.Independent.Frontier18.P01
  (Channel IsPositive TraceOperatorLE traceSecond boundedConjugation)

namespace TakeokaWildeNoise

attribute [local instance] Classical.propDecidable

/-- The **environment-parametrized channel** (Eq. (2), p. 2)
`N(L) = Tr_{E'}{U (L ⊗ θ) U†}` for a unitary `U : ℓ²(A) ⊗ ℓ²(E) → ℓ²(B) ⊗ ℓ²(E')` and an
environment state `θ` on `ℓ²(E)`. -/
def envChannel {A B E E' : Type} (U : Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E'))
    (θ : Matrix E E ℂ) (L : Matrix A A ℂ) : Matrix B B ℂ :=
  traceSecond (boundedConjugation U.toLinearIsometry.toContinuousLinearMap (productCoeff L θ))

/-- A **POVM** on `ℓ²(I)` with outcomes `X` (countable): `Λ^x ≥ 0`, every finite partial sum is
`≤ I`, and `∑ₓ Λ^x = I` entrywise. -/
structure POVM (I X : Type) where
  /-- The effects `Λ^x`. -/
  eff : X → Matrix I I ℂ
  pos : ∀ x, IsPositive (eff x)
  partial_le : ∀ s : Finset X, TraceOperatorLE (∑ x ∈ s, eff x) 1
  sum_eq : ∀ i j, HasSum (fun x => eff x i j) (if i = j then 1 else 0)

/-- An **adaptive strategy with `M = n + 1` calls** to a channel from `ℓ²(A)` to `ℓ²(B)`
(Eq. (1), Fig. 1, pp. 1-2). -/
structure AdaptiveStrategy (A B : Type) (n : ℕ) where
  /-- Memory systems `R₀, …, R_n` (the paper's `R₁, …, R_M`); only `k ≤ n` is used. -/
  R : ℕ → Type
  /-- The input state `ρ_{R₁A₁}`. -/
  input : State (R 0 × A)
  /-- The interleaved channels `𝒜ᵏ : Rₖ ⊗ Bₖ → Rₖ₊₁ ⊗ Aₖ₊₁`, `k < n`. -/
  adapt : ∀ k : ℕ, k < n → Channel (R k × B) (R (k + 1) × A)
  /-- The outcome set `X̂` of the final measurement (countable). -/
  Out : Type
  [countable : Countable Out]
  /-- The final measurement `{Λ^x̂}` on `R_n ⊗ B`. -/
  povm : POVM (R n × B) Out

namespace AdaptiveStrategy

variable {A B : Type} {n : ℕ}

/-- The state of `Rₖ ⊗ Bₖ` after the `(k+1)`-st call of the channel `N` (acting on the second
factor only): `stage 0 = (id ⊗ N)(ρ)`, `stage (k+1) = (id ⊗ N)(𝒜ᵏ(stage k))`. -/
def stage (S : AdaptiveStrategy A B n) (N : Matrix A A ℂ → Matrix B B ℂ) :
    (k : ℕ) → k ≤ n → Matrix (S.R k × B) (S.R k × B) ℂ
  | 0, _ => applySecond N S.input.coefficients
  | k + 1, h => applySecond N ((S.adapt k (by omega)).val (stage S N k (by omega)))

/-- The **output law** (Born rule, Eq. (1)):
`p_{X̂|X}(x̂) = Tr{Λ^x̂ (N ∘ 𝒜^{M−1} ∘ ⋯ ∘ 𝒜¹ ∘ N)(ρ)}` when every call is to the channel `N`. -/
def law (S : AdaptiveStrategy A B n) (N : Matrix A A ℂ → Matrix B B ℂ) (x : S.Out) : ℝ :=
  (traceMul (S.povm.eff x) (S.stage N n le_rfl)).re

end AdaptiveStrategy

end TakeokaWildeNoise


