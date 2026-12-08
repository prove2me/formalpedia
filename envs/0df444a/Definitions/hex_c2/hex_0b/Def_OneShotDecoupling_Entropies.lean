-- Prove2me | Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies
-- name    : OneShotDecoupling_Entropies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:23.090974+00:00
-- url     : https://prove2.me/theorems/c20bcf70-b00e-549b-ba90-4370b1ab9a3a
-- title:
--   Conditional max-entropy, $H_{\max|\sigma}$, $H_{\min|\sigma}$, collision entropy $H_2$, smooth max-entropy (Defs. 2.2–2.11)
-- statement:
--   All logarithms are base 2 (footnote 4). $H_{\min}$, the purified distance and $H^\varepsilon_{\min}$ are the published `LeftoverQKD` definitions. This module adds:
--
--   * **Definition 2.2** (7): $H_{\max}(A|B)_\rho=\sup_{\sigma_B\in\mathcal S_=(\mathcal H_B)}\log F(\rho_{AB},\mathbb 1_A\otimes\sigma_B)^2$.
--   * **Definition 2.10** (21): $H_{\max}(A|B)_{\rho|\sigma}=\log F(\rho_{AB},\mathbb 1_A\otimes\sigma_B)^2$, and **Definition 2.11** (22): $H_{\min}(A|B)_{\rho|\sigma}=\sup\{\lambda\in\mathbb R:2^{-\lambda}\mathbb 1_A\otimes\sigma_B-\rho_{AB}\ge0\}$.
--   * **Definition 2.9** (20): $H_2(A|B)_\rho=\sup_{\sigma_B}-\log\operatorname{Tr}\big[\big((\mathbb 1_A\otimes\sigma_B^{-1/4})\rho_{AB}(\mathbb 1_A\otimes\sigma_B^{-1/4})\big)^2\big]$ over normalized $\sigma_B$ with $\operatorname{supp}\rho_B\subseteq\operatorname{supp}\sigma_B$.
--   * **Definition 2.4** (12): $H^\varepsilon_{\max}(A|B)_\rho=\inf_{\hat\rho\in\mathcal B^\varepsilon(\rho)}H_{\max}(A|B)_{\hat\rho}$ over the ball (10) of **subnormalized** $\hat\rho$ with $P(\rho,\hat\rho)\le\varepsilon$.
--   * The classical–quantum states $\sum_xp_x\rho^x_{AB}\otimes|x\rangle\langle x|_X$ (Lemmas A.5–A.6) and $\sum_xp_x\rho^x_{AB}\otimes|x\rangle\langle x|_X\otimes|x\rangle\langle x|_{X'}$ (Lemma A.7).
--
--   **Formalization Note.** Every entropy takes values in `EReal`: $\log0=-\infty$, so $H_{\max}(0)=-\infty$, $H_2(0)=+\infty$, and for a normalized $\rho$ and $\varepsilon\ge1$ the ball contains $0$, giving $H^\varepsilon_{\max}=-\infty$. In $H_2$ the inverse power $\sigma_B^{-1/4}$ is taken on the support, and the supremum is restricted to $\operatorname{supp}\rho_B\subseteq\operatorname{supp}\sigma_B$ (declared reading of (20); without it, a $\sigma_B$ orthogonal to $\rho_B$ would give the junk value $+\infty$). The formula is applied to every positive semidefinite operator, as Theorem 3.3 requires. Suprema over normalized $\sigma_B$ are the paper's maxima (p. 8).
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Section 2.2, Definitions 2.2, 2.4, 2.9, 2.10, 2.11, pp. 6–8; Lemmas A.5–A.7, pp. 32–33

import Mathlib
import Definitions.hex_35.hex_e8.Def_OneShotDecoupling_Basic

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-!
# Conditional min-, max- and collision entropies and their smooth versions

Dupuis, Berta, Wullschleger, Renner, *One-Shot Decoupling*, arXiv:1012.6044v3, Section 2.2,
pp. 6–8: Definitions 2.2, 2.4, 2.9, 2.10, 2.11.

The conditional min-entropy `H_min(A|B)_ρ` of Definition 2.2, the generalized fidelity and
purified distance of Definition 2.3, and the smooth min-entropy `H^ε_min(A|B)_ρ` of
Definition 2.4 (a supremum over the ball `B^ε(ρ)` of **subnormalized** states) are the published
`LeftoverQKD.minEntropy`, `LeftoverQKD.genFidelity`, `LeftoverQKD.purifiedDist` and
`LeftoverQKD.smoothHmin`; `LeftoverQKD.twoPow : EReal → ℝ≥0∞` is `x ↦ 2^x` with `2^{−∞} = 0`,
and `LeftoverQKD.log2E : ℝ≥0∞ → EReal` is `log₂` with `log₂ 0 = −∞`. All logarithms are base 2
(footnote 4). Every entropy is `EReal`-valued: `H_min(0) = H_2(0) = +∞`, `H_max(0) = −∞`.
-/

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Definition 2.2**, (7), p. 6: the conditional max-entropy
`H_max(A|B)_ρ = sup_{σ_B ∈ S_=(H_B)} log F(ρ_AB, 𝟙_A ⊗ σ_B)²` with the root fidelity
`F(ρ, σ) = ‖√ρ √σ‖₁`; `log 0 = −∞`, so `H_max(A|B)_0 = −∞`. -/
noncomputable def Hmax (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  sSup {y : EReal | ∃ σ : Matrix B B ℂ, LeftoverQKD.IsState σ ∧
    y = LeftoverQKD.log2E (ENNReal.ofReal (fid ρ ((1 : Matrix A A ℂ) ⊗ₖ σ) ^ 2))}

/-- **Definition 2.10**, (21), p. 8: `H_max(A|B)_{ρ|σ} = log F(ρ_AB, 𝟙_A ⊗ σ_B)²` for a fixed
`σ_B` (`log 0 = −∞`). -/
noncomputable def HmaxGiven (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix B B ℂ) : EReal :=
  LeftoverQKD.log2E (ENNReal.ofReal (fid ρ ((1 : Matrix A A ℂ) ⊗ₖ σ) ^ 2))

/-- **Definition 2.11**, (22), p. 8: `H_min(A|B)_{ρ|σ} = sup{λ ∈ ℝ : 2^{−λ} 𝟙_A ⊗ σ_B − ρ_AB ≥ 0}`
for a fixed `σ_B` (`sup ∅ = −∞`, `+∞` for `ρ = 0`). -/
noncomputable def HminGiven (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix B B ℂ) : EReal :=
  sSup {y : EReal | ∃ l : ℝ, y = (l : EReal) ∧
    (((Real.rpow 2 (-l) : ℝ) : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ σ) - ρ).PosSemidef}

/-- **Definition 2.9**, (20), p. 8: the conditional collision entropy
`H_2(A|B)_ρ = sup_{σ_B ∈ S_=(H_B)} −log Tr[((𝟙_A ⊗ σ_B^{−1/4}) ρ_AB (𝟙_A ⊗ σ_B^{−1/4}))²]`.

Reading (declared): the supremum runs over the normalized `σ_B` with `supp ρ_B ⊆ supp σ_B`, on which
`σ_B^{−1/4}` is the inverse power on the support (`rpowM`), and the formula is applied to every
positive semidefinite `ρ_AB` (Theorem 3.3 evaluates it at `τ_AB = J(T)` of an arbitrary CPM).
`−log 0 = +∞`, so `H_2(A|B)_0 = +∞`. -/
noncomputable def H2 (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  sSup {y : EReal | ∃ σ : Matrix B B ℂ, LeftoverQKD.IsState σ ∧ SuppLE (QFairEx.ptraceLeft ρ) σ ∧
    y = -LeftoverQKD.log2E (ENNReal.ofReal
      ((((1 : Matrix A A ℂ) ⊗ₖ rpowM σ (-1 / 4)) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ rpowM σ (-1 / 4))) ^ 2
        ).trace.re)}

/-- **Definition 2.4**, (12), p. 7: the `ε`-smooth conditional max-entropy
`H^ε_max(A|B)_ρ = inf_{ρ̂ ∈ B^ε(ρ)} H_max(A|B)_ρ̂`, over the ball
`B^ε(ρ) = {ρ' ∈ S_≤ : P(ρ', ρ) ≤ ε}` (10) of subnormalized operators in purified distance
(Definition 2.3, generalized fidelity). For a normalized `ρ` and `ε ≥ 1` the ball contains `0`
and the value is `−∞`. -/
noncomputable def smoothHmax (ε : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  sInf {y : EReal | ∃ ρ' : Matrix (A × B) (A × B) ℂ, LeftoverQKD.IsSubnorm ρ' ∧
    LeftoverQKD.purifiedDist ρ ρ' ≤ ε ∧ y = Hmax ρ'}

/-- The classical–quantum state `ρ_ABX = Σ_x p_x ρ^x_AB ⊗ |x⟩⟨x|_X` of Lemmas A.5–A.6 (p. 32), on
`H_A ⊗ (H_B ⊗ H_X)` (the conditioning system is `BX`), with `{|x⟩}` the standard basis of `ℂ^X`. -/
noncomputable def cqState {X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (ρx : X → Matrix (A × B) (A × B) ℂ) : Matrix (A × (B × X)) (A × (B × X)) ℂ :=
  Matrix.of fun r s => if r.2.2 = s.2.2 then ((p r.2.2 : ℝ) : ℂ) * ρx r.2.2 (r.1, r.2.1) (s.1, s.2.1) else 0

/-- The state `ρ_ABXX' = Σ_x p_x ρ^x_AB ⊗ |x⟩⟨x|_X ⊗ |x⟩⟨x|_{X'}` of Lemma A.7 (p. 33), on
`(H_A ⊗ H_{X'}) ⊗ (H_B ⊗ H_X)` (systems `AX'` given `BX`), `H_{X'} ≅ H_X`. -/
noncomputable def cqStateCopy {X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (ρx : X → Matrix (A × B) (A × B) ℂ) : Matrix ((A × X) × (B × X)) ((A × X) × (B × X)) ℂ :=
  Matrix.of fun r s =>
    if r.1.2 = r.2.2 ∧ s.1.2 = s.2.2 ∧ r.2.2 = s.2.2 then
      ((p r.2.2 : ℝ) : ℂ) * ρx r.2.2 (r.1.1, r.2.1) (s.1.1, s.2.1)
    else 0

end OneShotDecoupling


