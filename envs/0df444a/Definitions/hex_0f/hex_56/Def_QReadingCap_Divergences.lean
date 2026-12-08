-- Prove2me | Definitions.hex_0f.hex_56.Def_QReadingCap_Divergences
-- name    : QReadingCap_Divergences
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:41.538787+00:00
-- url     : https://prove2.me/theorems/0f56c3e2-335c-5444-b933-1eed27723ae1
-- title:
--   Sandwiched Rényi relative entropy $\tilde D_\alpha$, Rényi mutual information $\tilde I_\alpha$ and hypothesis-testing divergence $D^\varepsilon_h$ (bits)
-- statement:
--   For finite-dimensional states, in bits and with values in $\overline{\mathbb R}$:
--
--   - $\tilde D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log_2\operatorname{Tr}\big[(\sigma^{\frac{1-\alpha}{2\alpha}}\rho\,\sigma^{\frac{1-\alpha}{2\alpha}})^\alpha\big]$ (II.16), set to $+\infty$ when $\alpha>1$ and $\operatorname{supp}\rho\not\subseteq\operatorname{supp}\sigma$. Powers are taken by the functional calculus; negative powers act on the support of $\sigma$.
--   - $\tilde I_\alpha(X;E)_\theta=\min_{\sigma_E}\tilde D_\alpha(\theta_{XE}\|\theta_X\otimes\sigma_E)$ (II.20), the infimum over states $\sigma_E$.
--   - $D^\varepsilon_h(\rho\|\sigma)=-\log_2\inf\{\operatorname{Tr}\Lambda\sigma:0\le\Lambda\le I,\ \operatorname{Tr}\Lambda\rho\ge1-\varepsilon\}$ (II.21), written as the supremum of $-\log_2\operatorname{Tr}\Lambda\sigma$ over feasible tests, with $-\log_2 0=+\infty$.
--
--   **Formalization Note** A vanishing trace in $\tilde D_\alpha$ gives $+\infty$ (the limit value). $-\log_2$ is decreasing and continuous, so the supremum form equals $-\log_2$ of the infimum, including the value $+\infty$.
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Section II-B (pp. 3–4, (II.16), (II.20), (II.21))

import Mathlib
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3,
Section II-B, pp. 3–4: the sandwiched Rényi relative entropy (II.16), the sandwiched Rényi mutual
information (II.20), and the ε-hypothesis-testing divergence (II.21), all in bits, for
finite-dimensional systems. Values are extended reals, so `+∞` is a value and never a junk `0`.

* `sandwichedRenyi α ρ σ = D̃_α(ρ‖σ) = (α − 1)⁻¹ log₂ Tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]`, `+∞` if
  `α > 1` and `supp ρ ⊄ supp σ` (powers by the functional calculus; negative powers act on the
  support of `σ`, i.e. as the generalized inverse).
* `renyiMI α θ = Ĩ_α(X;E)_θ = min_{σ_E} D̃_α(θ_{XE} ‖ θ_X ⊗ σ_E)`.
* `hypTest ε ρ σ = D^ε_h(ρ‖σ) = −log₂ inf {Tr Λσ : 0 ≤ Λ ≤ I, Tr Λρ ≥ 1 − ε}`.
-/

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QReadingCap

attribute [local instance] Classical.propDecidable

/-- `−log₂ t` as an extended real, with `−log₂ 0 = +∞`. -/
def negLog2 (t : ℝ) : EReal :=
  if t ≤ 0 then ⊤ else ((-Real.logb 2 t : ℝ) : EReal)

/-- Sandwiched Rényi relative entropy in bits, Eq. (II.16), for `α ∈ (0,1) ∪ (1,∞)`:
`D̃_α(ρ‖σ) = (α−1)⁻¹ log₂ Tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]`, set to `+∞` when `α > 1` and
`supp ρ ⊄ supp σ` (some vector of `ker σ` is not in `ker ρ`); a vanishing trace gives `+∞`. -/
def sandwichedRenyi {α : Type} [Fintype α] [DecidableEq α] (a : ℝ) (ρ σ : Matrix α α ℂ) :
    EReal :=
  if 1 < a ∧ ¬ (∀ v : α → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) then ⊤ else
    let s : ℝ := (1 - a) / (2 * a)
    let Q : Matrix α α ℂ := cfc (fun t : ℝ => t ^ s) σ * ρ * cfc (fun t : ℝ => t ^ s) σ
    let t : ℝ := (cfc (fun u : ℝ => u ^ a) Q).trace.re
    if t ≤ 0 then ⊤ else (((a - 1)⁻¹ * Real.logb 2 t : ℝ) : EReal)

/-- Sandwiched Rényi mutual information, Eq. (II.20):
`Ĩ_α(X;E)_θ = min_{σ_E} D̃_α(θ_{XE} ‖ θ_X ⊗ σ_E)`, the infimum over states `σ_E`. -/
def renyiMI {χ ε : Type} [Fintype χ] [DecidableEq χ] [Fintype ε] [DecidableEq ε] (a : ℝ)
    (θ : Matrix (χ × ε) (χ × ε) ℂ) : EReal :=
  ⨅ (σ : Matrix ε ε ℂ) (_ : σ.PosSemidef ∧ σ.trace = 1),
    sandwichedRenyi a θ (trR θ ⊗ₖ σ)

/-- ε-hypothesis-testing divergence in bits, Eq. (II.21):
`D^ε_h(ρ‖σ) = −log₂ inf_Λ {Tr Λσ : 0 ≤ Λ ≤ I, Tr Λρ ≥ 1 − ε}`, written as the supremum of
`−log₂ Tr Λσ` over the feasible tests (`−log₂` is decreasing and continuous; `−log₂ 0 = +∞`). -/
def hypTest {α : Type} [Fintype α] [DecidableEq α] (ε : ℝ) (ρ σ : Matrix α α ℂ) : EReal :=
  ⨆ (Λ : Matrix α α ℂ) (_ : Λ.PosSemidef ∧ (1 - Λ).PosSemidef ∧ 1 - ε ≤ (Λ * ρ).trace.re),
    negLog2 (Λ * σ).trace.re

end QReadingCap


