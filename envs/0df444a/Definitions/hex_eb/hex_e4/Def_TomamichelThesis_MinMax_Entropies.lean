-- Prove2me | Definitions.hex_eb.hex_e4.Def_TomamichelThesis_MinMax_Entropies
-- name    : TomamichelThesis_MinMax_Entropies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:31:12.822519+00:00
-- url     : https://prove2.me/theorems/ebe49e2c-ccfc-589d-840e-3365d0b28dbf
-- title:
--   The SDP functional $\Phi_{A|B}$ and the conditional min-, max- and von Neumann entropies $H_{\min}(A|B)_\rho$, $H_{\max}(A|B)_\rho$, $H(A|B)_\rho$
-- statement:
--   Logarithms are binary. Let $\rho_{AB}$ be an operator on $\mathcal H_A\otimes\mathcal H_B$ and $\rho_B=\operatorname{tr}_A\rho_{AB}$.
--
--   * **The functional $\Phi$** (Section 4.5, p. 65): for Hermitian $K$ on $\mathcal H_{AB}$,
--   $$\Phi_{A|B}(K)=\min\{\operatorname{tr}\sigma_B:\ \sigma_B\ge0,\ 1_A\otimes\sigma_B\ge K\}.$$
--   * **Conditional min-entropy** (Definition 4.1): for $\rho_{AB}\in\mathcal S_\le(\mathcal H_{AB})$,
--   $$H_{\min}(A|B)_\rho=\max_{\sigma\in\mathcal S_\le(\mathcal H_B)}\sup\{\lambda\in\mathbb R:\ \rho_{AB}\le 2^{-\lambda}\,1_A\otimes\sigma_B\}.$$
--   * **Conditional max-entropy** (Definition 4.2): for $\rho_{AB}\in\mathcal S_\le(\mathcal H_{AB})$,
--   $$H_{\max}(A|B)_\rho=\max_{\sigma\in\mathcal S_\le(\mathcal H_B)}\log\big\|\sqrt{\rho_{AB}}\sqrt{1_A\otimes\sigma_B}\big\|_1^2.$$
--   * **Conditional von Neumann entropy** (Definition 4.3): $H(A|B)_\rho=H(\rho_{AB})-H(\rho_B)$ with $H(\rho)=-\operatorname{tr}(\rho\log\rho)$, for sub-normalized $\rho$ without renormalizing.
--
--   **Formalization Note** `Phi` is the real infimum of the feasible values $\operatorname{tr}\sigma$; for Hermitian $K$ the set is nonempty and bounded below by $0$ and the minimum is attained. `Hmin` is the supremum over all pairs $(\sigma,\lambda)$ with $\sigma\in\mathcal S_\le$, which equals the max–sup of (4.3); for $\operatorname{tr}\rho>0$ the set is nonempty and bounded above (by $\log(d_A/\operatorname{tr}\rho)$). `Hmax` is $\log$ of the supremum of $\|\sqrt{\rho}\sqrt{1\otimes\sigma}\|_1^2$ over $\sigma\in\mathcal S_\le$; because $\log$ is increasing this is the maximum of the logarithms, and it avoids evaluating $\log 0$ (Lean's `Real.logb 2 0 = 0`) at a $\sigma$ orthogonal to $\rho_B$. The supremum is positive for $\rho\neq0$. The root fidelity is used, squared, as printed. $H$ is the published `ShadowTomography.QuantumLB.vnEntropy` (bits). Values of these functions outside their domains (non-Hermitian $K$, $\rho=0$) are not used by any statement.
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Definition 4.1 (p. 58), Definition 4.2 (p. 60), Definition 4.3 (p. 62), Section 4.5 (p. 65)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.MinMax

/-!
# The SDP functional Φ and the conditional min-, max- and von Neumann entropies

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Definition 4.1 (p. 58), Definition 4.2 (p. 60), Definition 4.3 (p. 62), Section 4.5 (p. 65).
Logarithms are binary (`Real.logb 2`, Table 3, p. 6). A bipartite operator on `H_A ⊗ H_B` is
indexed by `a × b`; `ρ_B = tr_A ρ_AB` is `WildeQIT.partialTraceLeft`.
-/

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- Section 4.5 (p. 65): the SDP functional `Φ_{A|B}(K) = min {tr σ_B : σ_B ≥ 0, 1_A ⊗ σ_B ≥ K}`
for Hermitian `K ∈ H(H_AB)`. (The feasible set is nonempty and bounded below by `0` for Hermitian
`K`, and the minimum is attained; on a non-Hermitian `K` the set is empty.) -/
noncomputable def Phi (K : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sInf {t : ℝ | ∃ σ : Matrix b b ℂ, σ.PosSemidef ∧
    ((1 : Matrix a a ℂ) ⊗ₖ σ - K).PosSemidef ∧ t = σ.trace.re}

/-- Definition 4.1 (p. 58): the min-entropy of `A` conditioned on `B` of `ρ_AB ∈ S≤(H_AB)`,
`H_min(A|B)_ρ = max_{σ ∈ S≤(H_B)} sup {λ ∈ ℝ : ρ_AB ≤ 2^{−λ} 1_A ⊗ σ_B}`, written as one
supremum over the pairs `(σ, λ)`. -/
noncomputable def Hmin (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sSup {lam : ℝ | ∃ σ : Matrix b b ℂ, IsSubnormalized σ ∧
    (((2 : ℝ) ^ (-lam) : ℝ) • ((1 : Matrix a a ℂ) ⊗ₖ σ) - ρ).PosSemidef}

/-- Definition 4.2 (p. 60): the max-entropy of `A` conditioned on `B` of `ρ_AB ∈ S≤(H_AB)`,
`H_max(A|B)_ρ = max_{σ ∈ S≤(H_B)} log ‖√ρ_AB √(1_A ⊗ σ_B)‖₁²`. Since `log` is increasing, this is
`log` of the maximum of `‖√ρ_AB √(1_A ⊗ σ_B)‖₁²`, which is how it is written here (the maximum is
positive for `ρ ≠ 0`, so no `log 0` occurs). -/
noncomputable def Hmax (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  Real.logb 2 (sSup {F : ℝ | ∃ σ : Matrix b b ℂ, IsSubnormalized σ ∧
    F = traceNorm (msqrt ρ * msqrt ((1 : Matrix a a ℂ) ⊗ₖ σ)) ^ 2})

/-- Definition 4.3 (p. 62): the conditional von Neumann entropy of `ρ_AB ∈ S≤(H_AB)`,
`H(A|B)_ρ = H(ρ_AB) − H(ρ_B)` with `H(ρ) = −tr(ρ log ρ)` (binary log), without renormalizing
`ρ`. `H` is the published `ShadowTomography.QuantumLB.vnEntropy` (`−∑ λ log₂ λ` over the
eigenvalues, which is `−tr(ρ log ρ)` for every positive semi-definite `ρ`). -/
noncomputable def condEntropy (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy ρ -
    ShadowTomography.QuantumLB.vnEntropy (WildeQIT.partialTraceLeft ρ)

end TomamichelThesis.MinMax


