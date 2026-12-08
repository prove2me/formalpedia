-- Prove2me | Definitions.hex_0d.hex_5a.Def_ApproxHolevo_Divergence
-- name    : ApproxHolevo_Divergence
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:19.783477+00:00
-- url     : https://prove2.me/theorems/0d5a2d0c-de50-52cc-8806-60dd674bcd12
-- title:
--   Generalized divergence (Definition II.1), direct-sum property and generalized channel divergence $\mathbf D(\mathcal N\Vert\mathcal M)$ (Definition II.2)
-- statement:
--   **Definition II.1.** A generalized divergence is a functional $\mathbf D:\mathcal D(H)\times\mathcal P(H)\to\mathbb R$, on every finite-dimensional system $H$, satisfying the monotonicity (data-processing) inequality $\mathbf D(\rho\Vert\sigma)\ge\mathbf D(\mathcal N(\rho)\Vert\mathcal N(\sigma))$ for every quantum channel $\mathcal N$ (between any two systems), every state $\rho$ and every positive semidefinite $\sigma$.
--
--   **Direct-sum property** (p. 4): $\mathbf D(\sum_xp_X(x)|x\rangle\langle x|\otimes\rho_x\Vert\sum_xp_X(x)|x\rangle\langle x|\otimes\sigma_x)=\sum_xp_X(x)\mathbf D(\rho_x\Vert\sigma_x)$ for every probability distribution $p_X$ and all states $\rho_x,\sigma_x$.
--
--   **Definition II.2.** $\mathbf D(\mathcal N\Vert\mathcal M)=\sup_{\rho_{RA}}\mathbf D(\mathcal N_{A\to B}(\rho_{RA})\Vert\mathcal M_{A\to B}(\rho_{RA}))$ over all mixed states $\rho_{RA}$ with arbitrarily large reference $R$.
--
--   **Formalization Note** The supremum is in $\mathbb R\cup\{\pm\infty\}$ (`EReal`), as it can be $+\infty$ for an unbounded divergence; references are $\mathbb C^r$ for every $r$. Monotonicity across systems is what yields the isometric and tensor invariance the paper derives from it.
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Definitions II.1 and II.2, p. 4

import Mathlib
import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic

/-!
# Generalized divergences and generalized channel divergences

arXiv:1709.01111v3, Definitions II.1 and II.2 and the direct-sum property (p. 4).
-/

noncomputable section

namespace ApproxHolevo

open Matrix
open scoped ComplexOrder

/-- **Definition II.1 (Generalized divergence).** A functional `D : 𝒟(H) × 𝒫(H) → ℝ`, given on
every finite-dimensional system `H`, satisfying the data-processing inequality
`D(ρ‖σ) ≥ D(N(ρ)‖N(σ))` for every state `ρ`, positive semidefinite `σ` and quantum channel
`N : H → K` between any two systems. Values of `D` outside `𝒟 × 𝒫` are never used. -/
structure GenDivergence where
  /-- The value `D(ρ‖σ)` on the system `H`. -/
  D : ∀ {H : Type} [Fintype H] [DecidableEq H], Matrix H H ℂ → Matrix H H ℂ → ℝ
  /-- Monotonicity (data processing) under every quantum channel. -/
  mono : ∀ {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    (N : Matrix H H ℂ → Matrix K K ℂ), IsChannel N →
    ∀ ρ σ : Matrix H H ℂ, IsState ρ → σ.PosSemidef → D (N ρ) (N σ) ≤ D ρ σ

/-- The **direct-sum property with respect to classical–quantum states** (p. 4):
`D(∑ₓ p(x)|x⟩⟨x| ⊗ ρₓ ‖ ∑ₓ p(x)|x⟩⟨x| ⊗ σₓ) = ∑ₓ p(x) D(ρₓ‖σₓ)` for every probability
distribution `p` on a finite alphabet and all states `ρₓ`, `σₓ`. -/
def HasDirectSum (Dv : GenDivergence) : Prop :=
  ∀ {X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    (p : X → ℝ) (ρ σ : X → Matrix H H ℂ), IsProbVec p → (∀ x, IsState (ρ x)) →
    (∀ x, IsState (σ x)) →
    Dv.D (cqState p ρ) (cqState p σ) = ∑ x, p x * Dv.D (ρ x) (σ x)

/-- **Definition II.2 (Generalized channel divergence).**
`D(N‖M) = sup_{ρ_{RA}} D(N_{A→B}(ρ_{RA}) ‖ M_{A→B}(ρ_{RA}))` over all mixed states `ρ_{RA}` with
an arbitrarily large reference `R` (here `R = Fin r` for every `r`). The supremum is taken in
`EReal`, since it may be `+∞`. -/
def chanDiv (Dv : GenDivergence) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (N M : Matrix A A ℂ → Matrix B B ℂ) : EReal :=
  ⨆ (r : ℕ) (ρ : Matrix (Fin r × A) (Fin r × A) ℂ) (_ : IsState ρ),
    ((Dv.D (idTensor N ρ) (idTensor M ρ) : ℝ) : EReal)

end ApproxHolevo


