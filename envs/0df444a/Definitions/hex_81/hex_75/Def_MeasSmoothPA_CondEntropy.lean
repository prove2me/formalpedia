-- Prove2me | Definitions.hex_81.hex_75.Def_MeasSmoothPA_CondEntropy
-- name    : MeasSmoothPA_CondEntropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:50:55.120591+00:00
-- url     : https://prove2.me/theorems/8175089a-9289-53b4-bb9a-bc6f54903f5c
-- title:
--   Conditional entropies $\mathbb H^\uparrow$, $\mathbb H^\downarrow$ (18), (95): measured smooth, measured Rényi, purified-smooth, sandwiched, Petz, min-entropy and von Neumann instances
-- statement:
--   For a divergence $\mathbb D$ and a bipartite operator $\rho_{AE}$ (18), (95):
--   $$\mathbb H^\uparrow(A|E)_\rho=-\inf_{\sigma_E\ge0,\ \operatorname{Tr}\sigma_E=1}\mathbb D(\rho_{AE}\|\mathbb 1_A\otimes\sigma_E),\qquad\mathbb H^\downarrow(A|E)_\rho=-\mathbb D(\rho_{AE}\|\mathbb 1_A\otimes\rho_E),$$
--   with $\rho_E=\operatorname{Tr}_A\rho_{AE}$. Instances: $H_2^{\varepsilon,\mathbb M,\uparrow}$ ($D_2^{\varepsilon,\mathbb M}$), $H_{\min}^{\varepsilon,\mathbb M,\uparrow/\downarrow}$ ($D_{\max}^{\varepsilon,\mathbb M}$), $H_\alpha^{\mathbb M,\uparrow}$ ($D_\alpha^{\mathbb M}$), $H_{\min}^{\varepsilon,P,\uparrow/\downarrow}$ ($D_{\max}^{\varepsilon,P}$), $\tilde H_\alpha^{\uparrow/\downarrow}$ ($\tilde D_\alpha$), $\bar H_\alpha^{\uparrow/\downarrow}$ ($\bar D_\alpha$), $H_{\min}^\downarrow$ ($D_{\max}$), and $H(A|E)_\rho=-D(\rho_{AE}\|\mathbb 1_A\otimes\rho_E)$, $V(A|E)_\rho=V(\rho_{AE}\|\mathbb 1_A\otimes\rho_E)$. The register $A$ is classical ($X$) in the privacy-amplification results and quantum in Corollary 20.
--
--   **Formalization Note** Values in `EReal`; the infimum over states is `⨅` in `EReal`. $H(A|E)$ and $V(A|E)$ are the real trace formulas: $\operatorname{supp}\rho_{AE}\subseteq\operatorname{supp}(\mathbb 1_A\otimes\rho_E)$ for every $\rho_{AE}\ge0$, so the relative entropy is finite there.
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Eq. (18), p. 8; Eq. (95), p. 26; H(X|E), V(X|E), pp. 30, 38

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-!
# Conditional entropies

Regula and Tomamichel, arXiv:2603.04493v5, Eq. (18) (p. 8), Eq. (95) (p. 26), and `H(X|E)`,
`V(X|E)` of Section V (pp. 30, 38).

For a divergence `𝔻` and a bipartite operator `ρ_AE` (indexed by `A × E`):
* `condUp 𝔻 ρ = ℍ^↑(A|E)_ρ = -inf_{σ_E ≥ 0, Tr σ_E = 1} 𝔻(ρ_AE‖𝟙_A ⊗ σ_E)`;
* `condDown 𝔻 ρ = ℍ^↓(A|E)_ρ = -𝔻(ρ_AE‖𝟙_A ⊗ ρ_E)`, with `ρ_E = Tr_A ρ_AE`.
The register `A` is classical (`X`) in the privacy-amplification statements and quantum in
Corollary 20. Values in `EReal`.

Named instances: `H_2^{ε,𝕄,↑}` (95), `H_min^{ε,𝕄,↑}`, `H_min^{ε,𝕄,↓}` (from `D_max^{ε,𝕄}`),
`H_α^{𝕄,↑}` (from `D_α^𝕄`), `H_min^{ε,P,↑}`, `H_min^{ε,P,↓}` (from `D_max^{ε,P}`), `H̃_α^{↑/↓}`
(sandwiched), `H̄_α^{↑/↓}` (Petz), the unsmoothed `H_min^↓` (from `D_max`), and the von Neumann
quantities `H(X|E)_ρ = -D(ρ_XE‖𝟙_X ⊗ ρ_E)`, `V(X|E)_ρ = V(ρ_XE‖𝟙_X ⊗ ρ_E)`.
-/

variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

/-- `ℍ^↑(A|E)_ρ = -inf_{σ_E state} 𝔻(ρ_AE‖𝟙_A ⊗ σ_E)` (18). -/
noncomputable def condUp (D : Matrix (A × E) (A × E) ℂ → Matrix (A × E) (A × E) ℂ → EReal)
    (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  - ⨅ (σ : Matrix E E ℂ) (_ : IsState σ), D ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)

/-- `ℍ^↓(A|E)_ρ = -𝔻(ρ_AE‖𝟙_A ⊗ ρ_E)` (18). -/
noncomputable def condDown (D : Matrix (A × E) (A × E) ℂ → Matrix (A × E) (A × E) ℂ → EReal)
    (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  - D ρ ((1 : Matrix A A ℂ) ⊗ₖ ptraceFst ρ)

/-- Measured smooth collision entropy `H_2^{ε,𝕄,↑}(A|E)_ρ` (95). -/
noncomputable def H2εMup (ε : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condUp (D2εM ε) ρ

/-- Measured smooth min-entropy `H_min^{ε,𝕄,↑}(A|E)_ρ`. -/
noncomputable def HminεMup (ε : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condUp (DmaxεM ε) ρ

/-- Measured smooth min-entropy `H_min^{ε,𝕄,↓}(A|E)_ρ`. -/
noncomputable def HminεMdown (ε : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condDown (DmaxεM ε) ρ

/-- Measured Rényi conditional entropy `H_α^{𝕄,↑}(A|E)_ρ`. -/
noncomputable def HαMup (α : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condUp (DαM α) ρ

/-- Purified-distance smooth min-entropy `H_min^{ε,P,↑}(A|E)_ρ`. -/
noncomputable def HminPup (ε : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condUp (DmaxP ε) ρ

/-- Purified-distance smooth min-entropy `H_min^{ε,P,↓}(A|E)_ρ`. -/
noncomputable def HminPdown (ε : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condDown (DmaxP ε) ρ

/-- Unsmoothed worst-case min-entropy `H_min^↓(A|E)_ρ = -D_max(ρ_AE‖𝟙_A ⊗ ρ_E)`. -/
noncomputable def HminDown (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condDown Dmax ρ

/-- Sandwiched Rényi conditional entropy `H̃_α^↑(A|E)_ρ`. -/
noncomputable def sandUp (α : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condUp (sandD α) ρ

/-- Sandwiched Rényi conditional entropy `H̃_α^↓(A|E)_ρ`. -/
noncomputable def sandDown (α : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condDown (sandD α) ρ

/-- Petz–Rényi conditional entropy `H̄_α^↑(A|E)_ρ`. -/
noncomputable def petzUp (α : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condUp (petzD α) ρ

/-- Petz–Rényi conditional entropy `H̄_α^↓(A|E)_ρ`. -/
noncomputable def petzDown (α : ℝ) (ρ : Matrix (A × E) (A × E) ℂ) : EReal :=
  condDown (petzD α) ρ

/-- Von Neumann conditional entropy `H(A|E)_ρ = -D(ρ_AE‖𝟙_A ⊗ ρ_E)`, as the real trace formula
(`supp ρ_AE ⊆ supp(𝟙_A ⊗ ρ_E)` holds for every `ρ_AE ≥ 0`, so `D` is finite). -/
noncomputable def condEntVN (ρ : Matrix (A × E) (A × E) ℂ) : ℝ :=
  - relEntReal ρ ((1 : Matrix A A ℂ) ⊗ₖ ptraceFst ρ)

/-- Conditional entropy variance `V(A|E)_ρ = V(ρ_AE‖𝟙_A ⊗ ρ_E)` (Corollary 24, p. 38). -/
noncomputable def condVarVN (ρ : Matrix (A × E) (A × E) ℂ) : ℝ :=
  relVar ρ ((1 : Matrix A A ℂ) ⊗ₖ ptraceFst ρ)

end MeasSmoothPA


