-- Prove2me | Definitions.hex_9d.hex_bc.Def_LRClustering_Main_Representation
-- name    : LRClustering_Main_Representation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T03:25:57.091977+00:00
-- url     : https://prove2.me/theorems/9dbc0e3c-105d-5d67-bdca-23eab4cecd10
-- title:
--   Representation with Hamiltonian: $e^{itH}$, $e^{-bH}$, $P_0$ and the correlation $\langle\Omega,A\tau_{ib}(B)\Omega\rangle$
-- statement:
--   Let $\mathcal K$ be a complex Hilbert space, let $\pi:\mathcal A_V\to\mathcal B(\mathcal K)$ be a $*$-homomorphism, and let $H$ be a self-adjoint, possibly unbounded, operator on $\mathcal K$ with projection-valued measure $P$ (so $H=\int E\,dP(E)$).
--
--   1. $e^{itH}=\int e^{itE}\,dP(E)$ and $e^{-bH}=\int e^{-bE}\,dP(E)$ are the bounded spectral integrals. The second is bounded for $b\ge0$ when $H\ge0$, i.e. when $P((-\infty,0))=0$.
--   2. $P_0=P(\{0\})$ is the orthogonal projection onto $\ker H$.
--   3. **$\pi$ implements the dynamics** if $\pi(\tau_t(A))=e^{itH}\pi(A)e^{-itH}$ for every $t\in\mathbb R$ and $A\in\mathcal A_V$ (p. 4).
--   4. **Imaginary-time correlation (Eq. (9)).** For $\Omega\in\mathcal K$, $A,B\in\mathcal A_V$ and $b\ge0$,
--   $$\langle\Omega,A\tau_{ib}(B)\Omega\rangle:=\langle\pi(A)^*\Omega,\ e^{-bH}\pi(B)\Omega\rangle .$$
--   When $H\Omega=0$ this is the paper's quantity: $\tau_{ib}(B)=e^{-bH}Be^{bH}$ and $e^{bH}\Omega=\Omega$.
--
--   In this language, $H\ge0$ is $P((-\infty,0))=0$, $H\Omega=0$ is $P(\{0\})\Omega=\Omega$, and $\mathrm{spec}(H)\cap(0,\gamma)=\emptyset$ is $P((0,\gamma))=0$.
--
--   **Formalization Note** The operator $H$ is represented by its projection-valued measure (published `TeschlQM.Shared.IsProjValuedMeasure`). By the spectral theorem, self-adjoint operators and projection-valued measures on the Borel sets of $\mathbb R$ correspond bijectively. The Hilbert space need not be separable. Functions of $H$ are the published `TeschlQM.Spectral.boundedSpectralIntegral`, the bounded operator with quadratic form $\psi\mapsto\int f\,d\mu_\psi$. For $e^{-bE}$ such an operator exists once $P((-\infty,0))=0$, because each $\mu_\psi$ is then carried by $[0,\infty)$, where $e^{-bE}\le1$. The correlation is defined through bounded operators only, since $\tau_{ib}(B)$ is in general unbounded. With $\pi$ explicit, the paper's $B^*$ is $\pi(B)^*=\pi(B^*)$.
-- source:
--   Nachtergaele, Sims, Lieb-Robinson Bounds and the Exponential Clustering Theorem, arXiv:math-ph/0506030v3, Sec. 2, p. 4 (representation, gap, $P_0$, Eq. (9))

import Mathlib
import Definitions.hex_28.hex_9a.Def_LRClustering_Main_Setting
import Definitions.hex_a1.hex_7d.Def_TeschlQM_Shared_IsProjValuedMeasure
import Definitions.hex_0d.hex_e2.Def_TeschlQM_Spectral_boundedSpectralIntegral

/-!
# A representation with a Hamiltonian, a ground state and the imaginary-time correlation

Nachtergaele and Sims, arXiv:math-ph/0506030v3, Sec. 2, p. 4, and Eq. (9).

The self-adjoint (possibly unbounded) operator `H` on the Hilbert space `K` is given by its
projection-valued measure `P` (spectral theorem; published `TeschlQM.Shared.IsProjValuedMeasure`).
Its functions are the bounded spectral integrals (published
`TeschlQM.Spectral.boundedSpectralIntegral`): `e^{itH} = ∫ e^{itE} dP(E)` and
`e^{−bH} = ∫ e^{−bE} dP(E)`. In this language `H ≥ 0` is `P((−∞, 0)) = 0`, `HΩ = 0` is
`P({0})Ω = Ω`, `spec(H) ∩ (0, γ) = ∅` is `P((0, γ)) = 0`, and `P_0 = P({0})` is the orthogonal
projection onto `ker H`.
-/

open scoped InnerProductSpace

noncomputable section

namespace LRClustering.Main

open TeschlQM.Spectral

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `e^{itH} = ∫ e^{itE} dP(E)` for the self-adjoint operator `H` with spectral measure `P`. -/
def expItH (P : Set ℝ → (K →L[ℂ] K)) (t : ℝ) : K →L[ℂ] K :=
  boundedSpectralIntegral P (fun E => Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)))

/-- `e^{−bH} = ∫ e^{−bE} dP(E)`, for `b ≥ 0` and `H ≥ 0` (`P((−∞,0)) = 0`), a bounded operator. -/
def expNegBH (P : Set ℝ → (K →L[ℂ] K)) (b : ℝ) : K →L[ℂ] K :=
  boundedSpectralIntegral P (fun E => ((Real.exp (-(b * E)) : ℝ) : ℂ))

/-- The ground-state projection `P_0`, the orthogonal projection onto `ker H`, i.e. `P({0})`. -/
def groundProj (P : Set ℝ → (K →L[ℂ] K)) : K →L[ℂ] K := P {0}

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The representation `π : A_V → B(K)` implements the dynamics through `H` (p. 4):
`π(τ_t(A)) = e^{itH} π(A) e^{−itH}` for every `t ∈ ℝ` and `A ∈ A_V`. -/
def Implements {n : V → ℕ} (Φ : Finset V → Obs n) (π : Obs n →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (P : Set ℝ → (K →L[ℂ] K)) : Prop :=
  ∀ (t : ℝ) (A : Obs n), π (dyn Φ t A) = expItH P t * π A * expItH P (-t)

/-- The imaginary-time ground-state correlation `⟨Ω, A τ_{ib}(B) Ω⟩` of Eq. (9) (p. 4), for
`b ≥ 0`. Since `τ_{ib}(B) = e^{−bH} B e^{bH}` and `e^{bH}Ω = Ω` (`HΩ = 0`), it is
`⟨π(A)* Ω, e^{−bH} π(B) Ω⟩`, which involves only bounded operators. -/
def correlation {n : V → ℕ} (π : Obs n →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (P : Set ℝ → (K →L[ℂ] K))
    (Ω : K) (A B : Obs n) (b : ℝ) : ℂ :=
  ⟪π (star A) Ω, expNegBH P b (π B Ω)⟫_ℂ

end LRClustering.Main


