-- Prove2me | Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
-- name    : LeftoverQKD_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:59.201458+00:00
-- url     : https://prove2.me/theorems/587a2428-7514-54e0-ac55-daf89964ec1d
-- title:
--   States, CQ operators, min-entropy $H_{\min}$ (A1), generalised fidelity (A2), purified distance (A3), smooth min-entropy (A4) and $\kappa(\varepsilon)$ (3)
-- statement:
--   All logarithms are base two. An operator $\rho\ge 0$ with $\operatorname{Tr}\rho\le 1$ is **subnormalised**; a **state** has trace one. A **classical–quantum (CQ)** operator on $XE$ is $\rho_{XE}=\sum_x |x\rangle\langle x|\otimes\rho^x_E$ for a finite set $X$; it is determined by its blocks $\rho^x_E$.
--
--   For $\rho_{AB}\ge0$ with $\operatorname{Tr}\rho_{AB}\le 1$, the **min-entropy** is (A1)
--   $$H_{\min}(A|B)_\rho=\sup\{\lambda:\ \rho_{AB}\le 2^{-\lambda}\,I_A\otimes\sigma_B,\ \sigma_B\ge0,\ \operatorname{Tr}\sigma_B=1\}.$$
--   The **generalised root fidelity** and **purified distance** are (A2), (A3)
--   $$F(\rho,\rho')=\|\sqrt\rho\sqrt{\rho'}\|_1+\sqrt{(1-\operatorname{Tr}\rho)(1-\operatorname{Tr}\rho')},\qquad P(\rho,\rho')=\sqrt{1-F(\rho,\rho')^2},$$
--   with $\|Y\|_1=\operatorname{Tr}\sqrt{Y^\dagger Y}$. The **smooth min-entropy** is (A4)
--   $$H^\varepsilon_{\min}(A|B)_\rho=\sup\{H_{\min}(A|B)_{\rho'}:\ \rho'_{AB}\ge0,\ \operatorname{Tr}\rho'_{AB}\le1,\ P(\rho_{AB},\rho'_{AB})\le\varepsilon\},$$
--   used for $\varepsilon<\sqrt{\operatorname{Tr}\rho}$. Finally (3), (A11)
--   $$\kappa(\varepsilon)=(1-\varepsilon^2)(1+3\varepsilon^2)\ \ (0\le\varepsilon\le 1/\sqrt3),\qquad \kappa(\varepsilon)=4/3\ \ (1/\sqrt3<\varepsilon<1).$$
--
--   **Formalization Note.** $H_{\min}$ and $H^\varepsilon_{\min}$ take values in the extended reals (`EReal`): $H_{\min}(A|B)_0=+\infty$ and an empty supremum is $-\infty$, never a junk $0$. `twoPow` is $x\mapsto 2^x$ from `EReal` to $[0,\infty]$ ($2^{-\infty}=0$, $2^{+\infty}=\infty$) and `log2E` its inverse. Square roots of positive semidefinite matrices are `CFC.sqrt`; the trace norm is the published `WildeQIT.traceNorm`. The CQ operator with blocks $\rho^x_E$ is `cqOp`. The first expression in (A1), $-\inf_{\sigma_B}D_{\max}(\rho_{AB}\|I_A\otimes\sigma_E)$, has a subscript typo ($\sigma_E$ for $\sigma_B$); the definition uses the second, explicit expression. $\kappa$ is defined on all of $\mathbb R$ by the same two cases; only $0\le\varepsilon<1$ is used.
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Appendix A.1, Eqs. (A1)–(A4), p. 15; Eq. (3), p. 4; Eq. (A11), p. 16

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-!
# States, classical–quantum operators, min-entropy, generalised fidelity, purified distance,
# smooth min-entropy and the factor `κ(ε)`

Tan, Regula, Tomamichel, *Making the most of leftovers: Improved privacy amplification for
quantum key distribution*, arXiv:2609.38306v1, Appendix A.1, Eqs. (A1)–(A4), p. 15; Eq. (3), p. 4
and Eq. (A11), p. 16.

* All logarithms are base two. A **subnormalised** operator is `ρ ≥ 0` with `Tr ρ ≤ 1`; a
  **(normalised) state** has `Tr σ = 1`.
* A **classical–quantum (CQ)** operator on `XE` is `ρ_XE = Σ_x |x⟩⟨x| ⊗ ρ^x_E`; it is given by its
  blocks `ρ^x_E` and `cqOp` assembles the block-diagonal matrix on `X × E`.
* **Min-entropy** (A1): `H_min(A|B)_ρ = sup{λ : ρ_AB ≤ 2^{−λ} I_A ⊗ σ_B, σ_B ≥ 0, Tr σ_B = 1}`.
* **Generalised root fidelity** (A2): `F(ρ, ρ') = ‖√ρ √ρ'‖₁ + √((1 − Tr ρ)(1 − Tr ρ'))`, with the trace
  norm `‖Y‖₁ = Tr √(Y†Y)` (the published `WildeQIT.traceNorm`).
* **Purified distance** (A3): `P(ρ, ρ') = √(1 − F(ρ, ρ')²)`.
* **Smooth min-entropy** (A4): `H^ε_min(A|B)_ρ = sup{H_min(A|B)_ρ' : ρ' ≥ 0, Tr ρ' ≤ 1, P(ρ, ρ') ≤ ε}`.
* `κ(ε) = (1 − ε²)(1 + 3ε²)` for `0 ≤ ε ≤ 1/√3`, `κ(ε) = 4/3` for `1/√3 < ε < 1` ((3), (A11)).

**Formalization Note.** The min-entropy and the smooth min-entropy are `EReal`-valued suprema:
`H_min(A|B)_0 = +∞` (every `λ` is feasible) and the supremum of an empty set is `⊥`, never a junk
`0`. `twoPow : EReal → ℝ≥0∞` is `x ↦ 2^x` with `2^{−∞} = 0`, `2^{+∞} = ∞`; `log2E : ℝ≥0∞ → EReal` is
its inverse (`log₂ 0 = −∞`, `log₂ ∞ = +∞`). `√·` of a positive semidefinite matrix is `CFC.sqrt`.
`κ` is defined on all of `ℝ` by the same two cases; only `0 ≤ ε < 1` is used.
-/

/-- A (normalised) state: positive semidefinite with trace one. -/
def IsState {d : Type} [Fintype d] (σ : Matrix d d ℂ) : Prop :=
  σ.PosSemidef ∧ σ.trace = 1

/-- A subnormalised operator: positive semidefinite with `Tr ρ ≤ 1`. -/
def IsSubnorm {d : Type} [Fintype d] (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace.re ≤ 1

/-- The classical–quantum operator `Σ_x |x⟩⟨x| ⊗ ρ^x_E` on `X × E` with blocks `ρ^x_E`. -/
def cqOp {X E : Type} [DecidableEq X] (ρ : X → Matrix E E ℂ) : Matrix (X × E) (X × E) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then ρ p.1 p.2 q.2 else 0

/-- A subnormalised classical–quantum state, given by its blocks: every `ρ^x_E ≥ 0` and
`Tr ρ_XE ≤ 1`. -/
def IsSubnormCQ {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
    (ρ : X → Matrix E E ℂ) : Prop :=
  (∀ x, (ρ x).PosSemidef) ∧ (cqOp ρ).trace.re ≤ 1

/-- `2^x` for an extended real `x`, in `ℝ≥0∞`: `2^{−∞} = 0`, `2^{+∞} = ∞`. -/
noncomputable def twoPow (x : EReal) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else if x = ⊥ then 0 else ENNReal.ofReal (Real.rpow 2 x.toReal)

/-- `log₂ y` for `y ∈ ℝ≥0∞`, in `EReal`: `log₂ 0 = −∞`, `log₂ ∞ = +∞`. -/
noncomputable def log2E (y : ℝ≥0∞) : EReal :=
  if y = 0 then ⊥ else if y = ⊤ then ⊤ else ((Real.logb 2 y.toReal : ℝ) : EReal)

/-- **Min-entropy** (A1): `H_min(A|B)_ρ = sup{λ : ρ_AB ≤ 2^{−λ} I_A ⊗ σ_B, σ_B ≥ 0, Tr σ_B = 1}`,
in `EReal` (`+∞` for `ρ = 0`). -/
noncomputable def minEntropy {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  sSup {y : EReal | ∃ (l : ℝ) (σ : Matrix B B ℂ), y = (l : EReal) ∧ IsState σ ∧
    ρ ≤ ((Real.rpow 2 (-l) : ℝ) : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ σ)}

/-- **Generalised root fidelity** (A2): `F(ρ, ρ') = ‖√ρ √ρ'‖₁ + √((1 − Tr ρ)(1 − Tr ρ'))`. -/
noncomputable def genFidelity {d : Type} [Fintype d] [DecidableEq d] (ρ ρ' : Matrix d d ℂ) : ℝ :=
  WildeQIT.traceNorm (CFC.sqrt ρ * CFC.sqrt ρ') +
    Real.sqrt ((1 - ρ.trace.re) * (1 - ρ'.trace.re))

/-- **Purified distance** (A3): `P(ρ, ρ') = √(1 − F(ρ, ρ')²)`. -/
noncomputable def purifiedDist {d : Type} [Fintype d] [DecidableEq d] (ρ ρ' : Matrix d d ℂ) : ℝ :=
  Real.sqrt (1 - genFidelity ρ ρ' ^ 2)

/-- **Smooth min-entropy** (A4): the supremum of `H_min(A|B)_ρ'` over subnormalised `ρ'_AB` with
`P(ρ, ρ') ≤ ε`, in `EReal`. -/
noncomputable def smoothHmin {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ε : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  sSup {y : EReal | ∃ ρ' : Matrix (A × B) (A × B) ℂ, IsSubnorm ρ' ∧ purifiedDist ρ ρ' ≤ ε ∧
    y = minEntropy ρ'}

/-- `κ(ε)` of (3) / (A11): `(1 − ε²)(1 + 3ε²)` for `ε ≤ 1/√3`, and `4/3` otherwise. -/
noncomputable def kappa (ε : ℝ) : ℝ :=
  if ε ≤ 1 / Real.sqrt 3 then (1 - ε ^ 2) * (1 + 3 * ε ^ 2) else 4 / 3

end LeftoverQKD


