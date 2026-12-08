-- Prove2me | Definitions.hex_8c.hex_79.Def_TomamichelThesis_Apps_Basic
-- name    : TomamichelThesis_Apps_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:07.820967+00:00
-- url     : https://prove2.me/theorems/8c79480f-fc24-5722-a0bd-5f077fda0486
-- title:
--   States S= and S≤, generalized trace distance, generalized fidelity, purified distance, ε-ball, conditional min-, max-, smooth and von Neumann entropies
-- statement:
--   Objects of Chapters 2–6 of the thesis used in Chapter 8. A finite-dimensional Hilbert space $\mathcal H$ is $\mathbb C^\iota$ for a finite index type $\iota$; operators are complex $\iota\times\iota$ matrices and $\mathcal P(\mathcal H)$ the positive semi-definite ones. A bipartite operator on $\mathcal H_A\otimes\mathcal H_B$ is indexed by $a\times b$.
--
--   * $\mathcal S_=(\mathcal H)=\{\rho\ge0:\operatorname{tr}\rho=1\}$, $\mathcal S_\le(\mathcal H)=\{\rho\ge0:0<\operatorname{tr}\rho\le1\}$ (p. 35).
--   * $\sqrt A$, $\{A\}_+$ by the continuous functional calculus; $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$.
--   * Generalized trace distance $D(\rho,\tau)=\max\{\operatorname{tr}\{\rho-\tau\}_+,\operatorname{tr}\{\tau-\rho\}_+\}$ (Definition 3.1, p. 47).
--   * Generalized fidelity $F(\rho,\tau)=\|\sqrt\rho\sqrt\tau\|_1+\sqrt{(1-\operatorname{tr}\rho)(1-\operatorname{tr}\tau)}$ (Definition 3.2 in the closed form of Lemma 3.1, p. 49; root fidelity), purified distance $P=\sqrt{1-F^2}$ (Definition 3.3), ε-ball $\mathcal B^\varepsilon(\rho)=\{\tau\in\mathcal S_\le:P(\tau,\rho)\le\varepsilon\}$ (Definition 5.1, p. 73).
--   * $1_A\otimes\sigma_B$, $\operatorname{tr}_A$, the regrouped i.i.d. state $\rho_{A^nB^n}=\rho_{AB}^{\otimes n}$.
--   * $\log_2$ and $2^x$ on $[-\infty,+\infty]$, and $g(\varepsilon)=-\log(1-\sqrt{1-\varepsilon^2})$.
--   * $H_{\min}(A|B)_\rho=\max_{\sigma\in\mathcal S_\le(\mathcal H_B)}\sup\{\lambda:\rho_{AB}\le2^{-\lambda}1_A\otimes\sigma_B\}$ (Definition 4.1), $H_{\max}(A|B)_\rho=\max_{\sigma\in\mathcal S_\le(\mathcal H_B)}\log\|\sqrt{\rho_{AB}}\sqrt{1_A\otimes\sigma_B}\|_1^2$ (Definition 4.2), the smooth entropies $H^\varepsilon_{\min}=\max_{\tilde\rho\in\mathcal B^\varepsilon(\rho)}H_{\min}(A|B)_{\tilde\rho}$ and $H^\varepsilon_{\max}=\min_{\tilde\rho\in\mathcal B^\varepsilon(\rho)}H_{\max}(A|B)_{\tilde\rho}$ (Definition 5.2, with the non-smooth entropy inside), all in $[-\infty,+\infty]$, and $H(A|B)_\rho=H(\rho_{AB})-H(\rho_B)$ (Definition 4.3).
--
--   **Formalization Note** The generalized fidelity is the closed form of Lemma 3.1 (equal to Definition 3.2 on $\mathcal S_\le$). The ε-ball is defined by the formula of Definition 5.1 for every $\varepsilon$. Maxima/minima over the compact ball are written as suprema/infima. These objects are redefined in this chapter's namespace: the chunk 01–04 drafts are not published, and the platform's smooth-entropy definitions (QIPFR, TCR09, FurrerMinMax, OneShotDecoupling) carry other conventions (squared fidelity, normalized σ, bundled imports).
-- source:
--   Marco Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Definitions 3.1, 3.2, 3.3, 4.1, 4.2, 4.3, 5.1, 5.2, Lemma 3.1, pp. 35, 47-49, 58, 60, 62, 73-74

import Mathlib

set_option autoImplicit false

open Matrix ComplexOrder

noncomputable section

/-!
# States, the generalized trace distance, the purified distance, the ε-ball and the conditional
min-, max-, smooth and von Neumann entropies used in Chapter 8
(Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Section 2.2.1, Definitions 3.1–3.3, Lemma 3.1, Definitions 4.1–4.3, 5.1, 5.2, Theorem 6.4)

A finite-dimensional Hilbert space `H` (p. 34) is `ι → ℂ` for a finite index type `ι`; operators
on `H` are `Matrix ι ι ℂ`, and `P(H)` is `Matrix.PosSemidef`. A bipartite operator on
`H_A ⊗ H_B` is indexed by `a × b` (first factor: the system whose entropy is taken; second: the
conditioning system). Logarithms are binary (Table 3, p. 6).

* `IsNormalized ρ` is `ρ ∈ S=(H)`; `IsSubnormalized ρ` is `ρ ∈ S≤(H)`, i.e. `ρ ≥ 0` and
  `0 < tr ρ ≤ 1` (p. 35, PDF 41): the zero operator is not sub-normalized.
* Functions of Hermitian operators use the continuous functional calculus `cfc`.
* `genTraceDist` is Definition 3.1 (p. 47); `genFidelity` is Definition 3.2 (p. 48) written in the
  closed form of Lemma 3.1 (p. 49), the root (unsquared) fidelity; `purifiedDist` is Definition 3.3.
* `ball ρ ε = {τ ∈ S≤(H) : P(τ, ρ) ≤ ε}` is Definition 5.1 (p. 73); it is defined by the same
  formula for every `ε` (the thesis states it for `0 ≤ ε < √tr ρ`).
* Entropies take values in `EReal`; `condMin`, `condMax` are Definitions 4.1, 4.2 (pp. 58, 60),
  `smoothCondMin`, `smoothCondMax` Definition 5.2 (p. 74, with the non-smooth entropy inside),
  `condEnt` Definition 4.3 (p. 62).
-/

namespace TomamichelThesis.Apps

section Basic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `ρ ∈ S=(H)`: a positive semi-definite operator of trace one (p. 35, PDF 41). -/
def IsNormalized (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- `ρ ∈ S≤(H)`: a positive semi-definite operator with `0 < tr ρ ≤ 1` (p. 35, PDF 41). -/
def IsSubnormalized (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ 0 < ρ.trace.re ∧ ρ.trace.re ≤ 1

/-- The operator square root `√A` of a positive operator. -/
def msqrt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.sqrt A

/-- The Schatten 1-norm `‖X‖₁ = tr √(X†X)`. -/
def traceNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℂ) : ℝ :=
  (cfc Real.sqrt (Xᴴ * X)).trace.re

/-- The positive part `{A}₊` of a Hermitian operator `A` (eigenvalues `x ↦ max x 0`). -/
def posPart (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => max x 0) A

/-- **Definition 3.1** (p. 47, PDF 53): the generalized trace distance
`D(ρ, τ) = max{tr{ρ − τ}₊, tr{τ − ρ}₊}`. -/
def genTraceDist (ρ τ : Matrix ι ι ℂ) : ℝ :=
  max (posPart (ρ - τ)).trace.re (posPart (τ - ρ)).trace.re

/-- The generalized fidelity of `ρ, τ ∈ S≤(H)` (Definition 3.2, p. 48, PDF 54), in the closed form
of Lemma 3.1 (Eq. (3.6), p. 49, PDF 55): `F(ρ, τ) = ‖√ρ√τ‖₁ + √((1 − tr ρ)(1 − tr τ))`. -/
def genFidelity (ρ τ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (msqrt ρ * msqrt τ) + Real.sqrt ((1 - ρ.trace.re) * (1 - τ.trace.re))

/-- **Definition 3.3** (p. 49, PDF 55): the purified distance `P(ρ, τ) = √(1 − F(ρ, τ)²)`. -/
def purifiedDist (ρ τ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (1 - genFidelity ρ τ ^ 2)

/-- **Definition 5.1** (p. 73, PDF 79): the ε-ball `B^ε(ρ) = {τ ∈ S≤(H) : P(τ, ρ) ≤ ε}`. -/
def ball (ρ : Matrix ι ι ℂ) (ε : ℝ) : Set (Matrix ι ι ℂ) :=
  {τ | IsSubnormalized τ ∧ purifiedDist τ ρ ≤ ε}

/-- The identity on `H_A` tensored with an operator on `H_B`: `1_A ⊗ σ_B`. -/
def idTensor (a : Type) [Fintype a] [DecidableEq a] {b : Type} (σ : Matrix b b ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix a a ℂ) σ

/-- The partial trace over `A` of an operator on `H_A ⊗ H_B`: `ρ_B = tr_A ρ_AB`. -/
def trA {a b : Type} [Fintype a] (ρ : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  Matrix.of fun j j' => ∑ i, ρ (i, j) (i, j')

/-- The i.i.d. product `ρ_{ZB}^{⊗n}` regrouped as an operator on `H_Z^{⊗n} ⊗ H_B^{⊗n}`, the state
`ρ_{ZⁿBⁿ}` of Section 8.1.2 (index `(Fin n → a) × (Fin n → b)`). -/
def jointPow {a b : Type} (ρ : Matrix (a × b) (a × b) ℂ) (n : ℕ) :
    Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
  Matrix.of fun x y => ∏ i, ρ (x.1 i, x.2 i) (y.1 i, y.2 i)

end Basic

/-- `log₂ x` in `EReal`, with `log₂ x = −∞` for `x ≤ 0`. -/
def log2E (x : ℝ) : EReal :=
  if x ≤ 0 then ⊥ else ((Real.logb 2 x : ℝ) : EReal)

/-- `log₂` on `[0, +∞]`: `log₂ (+∞) = +∞`, `log₂ 0 = −∞`. -/
def logE (x : EReal) : EReal :=
  if x = ⊤ then ⊤ else log2E x.toReal

/-- `2^x` on `[−∞, +∞]`: `2^{−∞} = 0`, `2^{+∞} = +∞`. -/
def exp2E (x : EReal) : EReal :=
  if x = ⊤ then ⊤ else if x = ⊥ then 0 else (((2 : ℝ) ^ x.toReal : ℝ) : EReal)

/-- `g(ε) = −log(1 − √(1 − ε²))` (Theorem 6.4, p. 99; Eq. (8.4), p. 130). -/
def gfun (ε : ℝ) : ℝ :=
  -Real.logb 2 (1 - Real.sqrt (1 - ε ^ 2))

section Conditional

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Definition 4.1** (p. 58, PDF 64): the conditional min-entropy
`H_min(A|B)_ρ = max_{σ_B ∈ S≤(H_B)} sup{λ ∈ ℝ : ρ_AB ≤ 2^{−λ} 1_A ⊗ σ_B}`, written as one
supremum (in `[−∞, +∞]`) over the feasible pairs `(σ_B, λ)`. -/
def condMin (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup {h : EReal | ∃ σ : Matrix b b ℂ, IsSubnormalized σ ∧ ∃ l : ℝ,
    (((2 : ℝ) ^ (-l)) • idTensor a σ - ρ).PosSemidef ∧ h = (l : EReal)}

/-- **Definition 4.2** (p. 60, PDF 66): the conditional max-entropy
`H_max(A|B)_ρ = max_{σ_B ∈ S≤(H_B)} log ‖√ρ_AB √(1_A ⊗ σ_B)‖₁²`. -/
def condMax (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup {h : EReal | ∃ σ : Matrix b b ℂ, IsSubnormalized σ ∧
    h = log2E (traceNorm (msqrt ρ * msqrt (idTensor a σ)) ^ 2)}

/-- **Definition 5.2** (p. 74, PDF 80, with the non-smooth entropy inside): the smooth
min-entropy `H^ε_min(A|B)_ρ = max_{ρ̃ ∈ B^ε(ρ_AB)} H_min(A|B)_ρ̃` (the maximum over the compact
ball written as a supremum). -/
def smoothCondMin (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup (condMin '' ball ρ ε)

/-- **Definition 5.2** (p. 74, PDF 80, with the non-smooth entropy inside): the smooth
max-entropy `H^ε_max(A|B)_ρ = min_{ρ̃ ∈ B^ε(ρ_AB)} H_max(A|B)_ρ̃` (the minimum over the compact
ball written as an infimum). -/
def smoothCondMax (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sInf (condMax '' ball ρ ε)

/-- The von Neumann entropy `H(ρ) = −tr(ρ log ρ)` (Definition 4.3, p. 62, PDF 68), with
`0 log 0 = 0`. -/
def vnEntropy {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  -(ρ * cfc (Real.logb 2) ρ).trace.re

/-- The conditional von Neumann entropy `H(A|B)_ρ = H(ρ_AB) − H(ρ_B)` (Definition 4.3). -/
def condEnt (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  vnEntropy ρ - vnEntropy (trA ρ)

end Conditional

end TomamichelThesis.Apps


