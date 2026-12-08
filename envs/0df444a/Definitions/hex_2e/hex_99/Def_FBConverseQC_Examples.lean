-- Prove2me | Definitions.hex_2e.hex_99.Def_FBConverseQC_Examples
-- name    : FBConverseQC_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:43.681689+00:00
-- url     : https://prove2.me/theorems/2e99a936-1e92-5bd8-b0e3-8a17f1324c50
-- title:
--   Classical channels, covariance, the twirl $\bar\rho_A$, the depolarising channel, the isotropic state and binomial error sums $\alpha_\ell$, $\beta_\ell$
-- statement:
--   * A **classical channel** (Section V B): $\mathcal E\circ\mathcal C_A=\mathcal E$ and $\mathcal C_B\circ\mathcal E=\mathcal E$.
--   * **Covariance** (143): $\mathcal E(U\tau U^\dagger)=V\mathcal E(\tau)V^\dagger$ for all $\tau$, for one pair of unitaries $(U,V)$, or for all $g\in G$ with $U=U(g)$, $V=V(g)$ unitary representations (140)-(141).
--   * The **twirl** $\bar\rho_A=\int_Gd\mu(g)\,U(g)\rho_AU(g)^\dagger$ (p. 12), the matrix integral taken entrywise.
--   * The $d$-dimensional **depolarising channel** (161): $\mathcal D(\tau)=(1-p)\tau+p\,\mathrm{Tr}(\tau)\,1/d$; the **isotropic state** $\phi(p)_{\tilde AB}=\mathcal D_{B|A}[\Phi_{\tilde AA}/d]$.
--   * $(q,1-q)^{\otimes n}$: the law of $n$ i.i.d. binary samples on $\mathrm{Fin}\,n\to\mathrm{Fin}\,2$, outcome $0$ with probability $q$.
--   * $\alpha_\ell=\sum_{j=0}^{\ell-1}\binom nj\mu^j(1-\mu)^{n-j}$ (166) and $\beta_\ell=\sum_{j=\ell}^{n}\binom nj\lambda^j(1-\lambda)^{n-j}$ (167).
--
--   **Formalization Note** The paper's $\mu$ is overloaded (maximally mixed state and a probability); here the probability is a parameter of $\alpha_\ell$. The Bochner integral of a matrix-valued function is taken entry by entry (the same matrix).
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Section V B, p. 10; Section V E, Eqs. (140)-(143), pp. 11-12; Section VI, Eqs. (161)-(167), p. 12

import Mathlib
import Definitions.hex_89.hex_b9.Def_FBConverseQC_Operations

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace FBConverseQC

/-!
# Classical channels, covariance, the depolarising channel and binomial tests

Matthews, Wehner, arXiv:1210.4722v2: Section V B (p. 10), Section V E Eqs. (140)-(143)
(p. 11), Section VI Eqs. (161)-(167) (p. 12).
-/

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A classical channel (Section V B): `E ∘ C_A = E` and `C_B ∘ E = E`, with `C` the completely
dephasing operation in the classical basis. -/
def IsClassicalChannel (E : QMap a b) : Prop :=
  E ∘ₗ dephaseMap a = E ∧ dephaseMap b ∘ₗ E = E

/-- Covariance (143) for a single pair of unitaries: `E(U τ U†) = V E(τ) V†` for every `τ`
(`U = U(g)`, `V = V(g)` in (140)-(141)). -/
def IsCovariantPair (U : Matrix a a ℂ) (V : Matrix b b ℂ) (E : QMap a b) : Prop :=
  ∀ τ : Matrix a a ℂ, E (U * τ * star U) = V * E τ * star V

/-- Group covariance (143): `E ∘ g_A = g_B ∘ E` for all `g ∈ G`, with
`g_A τ = U(g) τ U(g)†` (140) and `g_B τ = V(g) τ V(g)†` (141) for unitary representations
`U : G →* U(A)`, `V : G →* U(B)`. -/
def IsCovariant {G : Type} [Group G] (U : G →* Matrix.unitaryGroup a ℂ)
    (V : G →* Matrix.unitaryGroup b ℂ) (E : QMap a b) : Prop :=
  ∀ g : G, IsCovariantPair (U g : Matrix a a ℂ) (V g : Matrix b b ℂ) E

/-- The twirl `ρ̄_A := ∫_G dµ(g) g_A ρ_A = ∫ U(g) ρ_A U(g)† dµ(g)` (Section V E, p. 12), the
Bochner integral of the matrix-valued function taken entrywise. -/
def twirlAvg {G : Type} [Group G] [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    (U : G →* Matrix.unitaryGroup a ℂ) (ρ : Matrix a a ℂ) : Matrix a a ℂ :=
  Matrix.of fun i j => ∫ g, ((U g : Matrix a a ℂ) * ρ * star (U g : Matrix a a ℂ)) i j ∂μ

/-- The `d`-dimensional depolarising channel with parameter `p` (161):
`D(τ) = (1 − p) τ + p Tr(τ) µ`, `µ = 1/d` the maximally mixed state. -/
def depol (d : ℕ) (p : ℝ) : QMap (Fin d) (Fin d) :=
  ((1 - p : ℝ) : ℂ) • LinearMap.id +
    ((p / d : ℝ) : ℂ) • (Matrix.traceLinearMap (Fin d) ℂ ℂ).smulRight (1 : Matrix (Fin d) (Fin d) ℂ)

/-- The isotropic state `φ(p)_{ÃB} := D_{B|A}[Φ_{ÃA}/d]` (p. 12). -/
def isotropic (d : ℕ) (p : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  idTensor (Fin d) (depol d p) (((1 / d : ℝ) : ℂ) • maxEnt (Fin d))

/-- The law `(q, 1 − q)^{⊗n}` of `n` i.i.d. binary samples on `Fin n → Fin 2`, outcome `0` having
probability `q`. -/
def bernProd (n : ℕ) (q : ℝ) : (Fin n → Fin 2) → ℝ :=
  fun z => ∏ i, if z i = 0 then q else 1 - q

/-- `α_ℓ = Σ_{j=0}^{ℓ−1} C(n,j) µ^j (1 − µ)^{n−j}` (166). -/
def alphaBin (n : ℕ) (mu : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ j ∈ Finset.range ℓ, (n.choose j : ℝ) * mu ^ j * (1 - mu) ^ (n - j)

/-- `β_ℓ = Σ_{j=ℓ}^{n} C(n,j) λ^j (1 − λ)^{n−j}` (167). -/
def betaBin (n : ℕ) (lam : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ℓ n, (n.choose j : ℝ) * lam ^ j * (1 - lam) ^ (n - j)

end FBConverseQC


