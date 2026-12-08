-- Prove2me | Definitions.hex_a8.hex_55.Def_PrivAmpRenyi_SandwichedRenyi
-- name    : PrivAmpRenyi_SandwichedRenyi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:47.209842+00:00
-- url     : https://prove2.me/theorems/a855d7d6-0f83-5fa1-8b55-2267f673c043
-- title:
--   Definition 1 — sandwiched Rényi conditional entropy $H_\alpha(A|B)_{\rho|\sigma}$ and $H_\alpha(A|B)_\rho$
-- statement:
--   **Definition 1 (Sandwiched Rényi entropy).** Let $\rho_{AB}\in\mathrm D(A\otimes B)$, $\sigma_B\in\mathrm D(B)$ and $\alpha\in[\tfrac12,1)\cup(1,\infty)$. The sandwiched Rényi entropy of order $\alpha$ of $A$ given $\sigma_B$ is
--
--   $$
--   H_\alpha(A|B)_{\rho|\sigma}=\begin{cases}\dfrac1{1-\alpha}\log\operatorname{Tr}\Big[\big(\sigma_B^{\frac{1-\alpha}{2\alpha}}\rho_{AB}\sigma_B^{\frac{1-\alpha}{2\alpha}}\big)^\alpha\Big] & \text{if }\alpha<1\text{ and }\operatorname{Tr}[\rho\sigma]\neq0,\text{ or }\rho\in A\otimes\operatorname{supp}(\sigma),\\[4pt] -\infty&\text{otherwise,}\end{cases}
--   $$
--
--   and the sandwiched Rényi entropy of $A$ given $B$ is $H_\alpha(A|B)_\rho=\max_{\omega_B\in\mathrm D(B)}H_\alpha(A|B)_{\rho|\omega}$.
--
--   The finite branch $\frac1{1-\alpha}\log\operatorname{Tr}[(\sigma^{\frac{1-\alpha}{2\alpha}}\rho\,\sigma^{\frac{1-\alpha}{2\alpha}})^\alpha]$ is also given its own name; it is the value of $H_\alpha(A|B)_{\rho|\sigma}$ whenever $\rho$ is supported on $A\otimes\operatorname{supp}(\sigma)$. For $\alpha>1$ it satisfies $2^{\frac{1-\alpha}{\alpha}H_\alpha(A|B)_{\rho|\sigma}}=\|\sigma^{\frac{1-\alpha}{2\alpha}}\rho\,\sigma^{\frac{1-\alpha}{2\alpha}}\|_\alpha$ (the display on p. 6 prints the exponent as $\frac{\alpha-1}{\alpha}$, a sign typo; that identity is not part of this definition).
--
--   **Formalization Note** Logarithms are base 2 (on p. 12, $\log|C|$ is the number of output bits). $\sigma_B^{\frac{1-\alpha}{2\alpha}}$ acts as $\mathbb 1_A\otimes\sigma_B^{\frac{1-\alpha}{2\alpha}}$, the power taken on the support of $\sigma$; $\operatorname{Tr}[Y^\alpha]$ of the positive semidefinite sandwiched operator is computed by functional calculus; $\operatorname{Tr}[\rho\sigma]$ means $\operatorname{Tr}[\rho_{AB}(\mathbb 1_A\otimes\sigma_B)]$. The value lies in the extended reals so that $-\infty$ is represented. The paper's $\max$ is the supremum over all density operators $\omega_B$ (in the extended reals). Only $\alpha>1$ is used by the theorems; at $\alpha=1$, outside the paper's range, the formula has no meaning.
-- source:
--   Dupuis, Privacy amplification and decoupling without smoothing, arXiv:2105.05342v2, Definition 1, p. 4

import Mathlib
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic

open Matrix
open scoped Kronecker ComplexOrder

namespace PrivAmpRenyi

/-!
# Sandwiched Rényi conditional entropy (Definition 1)

Dupuis, arXiv:2105.05342v2, Definition 1, p. 4. For `ρ_AB ∈ D(A ⊗ B)`, `σ_B ∈ D(B)` and
`α ∈ [1/2, 1) ∪ (1, ∞)`,

`H_α(A|B)_{ρ|σ} = 1/(1-α) · log Tr[(σ_B^{(1-α)/(2α)} ρ_AB σ_B^{(1-α)/(2α)})^α]`

if `α < 1` and `Tr[ρσ] ≠ 0`, or `ρ ∈ A ⊗ supp(σ)`; and `-∞` otherwise. Further
`H_α(A|B)_ρ = max_{ω_B ∈ D(B)} H_α(A|B)_{ρ|ω}`.

**Formalization Note.** Logarithms are base 2 (p. 12: `log |C|` is the number of output bits).
`σ_B^{(1-α)/(2α)}` stands for `𝟙_A ⊗ σ_B^{(1-α)/(2α)}`, the power taken on the support of `σ`
(`genPow`). `Tr[Y^α]` of the positive semidefinite sandwiched operator is taken by the continuous
functional calculus (`traceRpow`). `Tr[ρσ]` is `Tr[ρ_AB (𝟙_A ⊗ σ_B)]`. The value lives in `EReal`
so that `-∞` is the paper's `-∞`. The optimized entropy is the supremum (`⨆` in `EReal`) over all
density operators `ω_B`; the paper writes `max`. Only `α > 1` is used in the mission; the formula is
the paper's for every `α` in its stated range, and `α = 1` (outside that range) gives a junk value.
-/

/-- `Tr[Y^α]` (real part) for a positive semidefinite `Y`, the power by functional calculus. -/
noncomputable def traceRpow {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) (Y : Matrix n n ℂ) :
    ℝ :=
  (cfc (fun x : ℝ => x ^ α) Y).trace.re

/-- The sandwiched operator `σ_E^{(1-α)/(2α)} X_AE σ_E^{(1-α)/(2α)}`, where `σ_E^{(1-α)/(2α)}`
acts as `𝟙_A ⊗ σ_E^{(1-α)/(2α)}` with the power on the support of `σ`. -/
noncomputable def sandwichedOp {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E]
    [DecidableEq E] (α : ℝ) (σ : Matrix E E ℂ) (X : Matrix (A × E) (A × E) ℂ) :
    Matrix (A × E) (A × E) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ genPow ((1 - α) / (2 * α)) σ) * X *
    ((1 : Matrix A A ℂ) ⊗ₖ genPow ((1 - α) / (2 * α)) σ)

/-- The finite branch of Definition 1:
`1/(1-α) · log₂ Tr[(σ^{(1-α)/(2α)} ρ σ^{(1-α)/(2α)})^α]`. It is `H_α(A|B)_{ρ|σ}` whenever the
first case of Definition 1 applies (e.g. `ρ` supported on `A ⊗ supp σ`). -/
noncomputable def sandwichedEntropy {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (α : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix B B ℂ) : ℝ :=
  (1 / (1 - α)) * Real.logb 2 (traceRpow α (sandwichedOp α σ ρ))

/-- **Definition 1** (p. 4). The sandwiched Rényi entropy `H_α(A|B)_{ρ|σ} ∈ [-∞, ∞)`: the formula
if `α < 1` and `Tr[ρσ] ≠ 0`, or `ρ ∈ A ⊗ supp(σ)`; `-∞` otherwise. -/
noncomputable def condRenyi {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (α : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix B B ℂ) : EReal :=
  open Classical in
  if (α < 1 ∧ (ρ * ((1 : Matrix A A ℂ) ⊗ₖ σ)).trace ≠ 0) ∨ SupportedOn ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)
  then ((sandwichedEntropy α ρ σ : ℝ) : EReal)
  else ⊥

/-- **Definition 1** (p. 4). `H_α(A|B)_ρ = max_{ω_B ∈ D(B)} H_α(A|B)_{ρ|ω}`, as a supremum in
`EReal` over all density operators `ω_B`. -/
noncomputable def condRenyiOpt {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (α : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  ⨆ ω : {ω : Matrix B B ℂ // IsDensity ω}, condRenyi α ρ ω.1

end PrivAmpRenyi


