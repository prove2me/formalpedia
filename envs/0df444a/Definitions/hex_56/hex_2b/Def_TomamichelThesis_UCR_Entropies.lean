-- Prove2me | Definitions.hex_56.hex_2b.Def_TomamichelThesis_UCR_Entropies
-- name    : TomamichelThesis_UCR_Entropies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:32:53.154297+00:00
-- url     : https://prove2.me/theorems/562befe1-d05f-5b5c-b6b1-87f5c427e99f
-- title:
--   Conditional min-, max- and von Neumann entropies, the ε-ball, the smooth min- and max-entropies and the relative min-entropy S_min
-- statement:
--   Logarithms are binary. For an operator $\rho_{AB}$ on $\mathcal H_A\otimes\mathcal H_B$:
--
--   * **Min-entropy** (Definition 4.1, p. 58): $H_{\min}(A|B)_\rho=\sup\{\lambda\in\mathbb R:\exists\sigma_B\in\mathcal S_\le(\mathcal H_B),\ \rho_{AB}\le2^{-\lambda}1_A\otimes\sigma_B\}$.
--   * **Max-entropy** (Definition 4.2, p. 60): $H_{\max}(A|B)_\rho=\log\sup_{\sigma_B\in\mathcal S_\le(\mathcal H_B)}\|\sqrt{\rho_{AB}}\sqrt{1_A\otimes\sigma_B}\|_1^2$.
--   * **Conditional von Neumann entropy** (Definition 4.3, p. 62): $H(A|B)_\rho=H(\rho_{AB})-H(\rho_B)$, $H(\rho)=-\operatorname{tr}\rho\log\rho$ (the published base-2 `vnEntropy`).
--   * **ε-ball** (Definition 5.1, p. 73): $B^\varepsilon(\rho)=\{\tau\in\mathcal S_\le:P(\tau,\rho)\le\varepsilon\}$, used for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$.
--   * **Smooth entropies** (Definition 5.2, p. 74, with the printed inner $H^\varepsilon$ read as the non-smooth entropy): $H^\varepsilon_{\min}(A|B)_\rho=\sup_{\tilde\rho\in B^\varepsilon(\rho)}H_{\min}(A|B)_{\tilde\rho}$ and $H^\varepsilon_{\max}(A|B)_\rho=\inf_{\tilde\rho\in B^\varepsilon(\rho)}H_{\max}(A|B)_{\tilde\rho}$ (the thesis's max and min over the compact ball).
--   * **Relative min-entropy** (Eq. (6.10), p. 94): $S_{\min}(A\|B)=\sup\{\lambda:A\le2^{-\lambda}B\}$ for $A,B\ge0$, valued in the extended reals ($-\infty$ if no $\lambda$ qualifies).
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Definition 4.1 (p. 58), Definition 4.2 (p. 60), Definition 4.3 (p. 62), Definition 5.1 (p. 73), Definition 5.2 (p. 74), Eq. (6.10) (p. 94)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-!
# Conditional min-, max- and von Neumann entropies, the ε-ball, the smooth entropies and the
relative min-entropy

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Definition 4.1 (p. 58), Definition 4.2 (p. 60), Definition 4.3 (p. 62), Definition 5.1 (p. 73),
Definition 5.2 (p. 74), Eq. (6.10) (p. 94). Logarithms are binary (`Real.logb 2`, Table 3, p. 6).
A bipartite operator on `H_A ⊗ H_B` is indexed by `a × b`; the first factor is the system whose
entropy is taken and the second the conditioning system.
-/

/-- **Definition 4.1** (p. 58): the min-entropy of `A` conditioned on `B` of `ρ_AB ∈ S≤(H_AB)`,
`H_min(A|B)_ρ = max_{σ ∈ S≤(H_B)} sup {λ ∈ ℝ : ρ_AB ≤ 2^{−λ} 1_A ⊗ σ_B}`, written as one
supremum over the pairs `(σ, λ)`. -/
noncomputable def Hmin {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sSup {lam : ℝ | ∃ σ : Matrix b b ℂ, TomamichelThesis.MinMax.IsSubnormalized σ ∧
    (((2 : ℝ) ^ (-lam) : ℝ) • ((1 : Matrix a a ℂ) ⊗ₖ σ) - ρ).PosSemidef}

/-- **Definition 4.2** (p. 60): the max-entropy of `A` conditioned on `B` of `ρ_AB ∈ S≤(H_AB)`,
`H_max(A|B)_ρ = max_{σ ∈ S≤(H_B)} log ‖√ρ_AB √(1_A ⊗ σ_B)‖₁²`, i.e. `log` of the maximum of
`‖√ρ_AB √(1_A ⊗ σ_B)‖₁²` (positive for `ρ ≠ 0`). -/
noncomputable def Hmax {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  Real.logb 2 (sSup {f : ℝ | ∃ σ : Matrix b b ℂ, TomamichelThesis.MinMax.IsSubnormalized σ ∧
    f = TomamichelThesis.MinMax.traceNorm (TomamichelThesis.MinMax.msqrt ρ * TomamichelThesis.MinMax.msqrt ((1 : Matrix a a ℂ) ⊗ₖ σ)) ^ 2})

/-- **Definition 4.3** (p. 62): the conditional von Neumann entropy
`H(A|B)_ρ = H(ρ_AB) − H(ρ_B)`, `H(ρ) = −tr(ρ log ρ)` (binary logarithm), with the published
`ShadowTomography.QuantumLB.vnEntropy` and `ρ_B = tr_A ρ_AB`. -/
noncomputable def condEntropy {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy ρ -
    ShadowTomography.QuantumLB.vnEntropy (WildeQIT.partialTraceLeft ρ)

/-- **Definition 5.1** (p. 73): the ε-ball `B^ε(H; ρ) = {τ ∈ S≤(H) : P(τ, ρ) ≤ ε}` around
`ρ ∈ S≤(H)`. The thesis defines it for `0 ≤ ε < √tr ρ`; every statement using it carries that
condition. -/
def epsBall {n : Type} [Fintype n] [DecidableEq n] (ε : ℝ) (ρ : Matrix n n ℂ) :
    Set (Matrix n n ℂ) :=
  {τ | TomamichelThesis.MinMax.IsSubnormalized τ ∧ TomamichelThesis.Smooth.purifiedDist τ ρ ≤ ε}

/-- **Definition 5.2** (p. 74, with the printed inner `H^ε_min` read as the non-smooth `H_min`):
the ε-smooth min-entropy `H^ε_min(A|B)_ρ = max_{ρ̃ ∈ B^ε(ρ_AB)} H_min(A|B)_ρ̃`. The maximum over
the compact ball is written as a supremum. -/
noncomputable def smoothHmin {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sSup (Hmin '' epsBall ε ρ)

/-- **Definition 5.2** (p. 74, with the printed inner `H^ε_max` read as the non-smooth `H_max`):
the ε-smooth max-entropy `H^ε_max(A|B)_ρ = min_{ρ̃ ∈ B^ε(ρ_AB)} H_max(A|B)_ρ̃`. The minimum over
the compact ball is written as an infimum. -/
noncomputable def smoothHmax {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sInf (Hmax '' epsBall ε ρ)

/-- **Eq. (6.10)** (p. 94): the relative min-entropy `S_min(A‖B) := sup {λ : A ≤ 2^{−λ} B}` of
`A, B ∈ P(H)`, in the extended reals: it is `−∞` (`⊥`) when no `λ` qualifies (the support of `A`
is not contained in that of `B`) and `+∞` (`⊤`) when `A = 0`. -/
noncomputable def Smin {n : Type} [Fintype n] (A B : Matrix n n ℂ) : EReal :=
  sSup ((fun l : ℝ => (l : EReal)) ''
    {l : ℝ | (((2 : ℝ) ^ (-l) : ℝ) • B - A).PosSemidef})

end TomamichelThesis.UCR


