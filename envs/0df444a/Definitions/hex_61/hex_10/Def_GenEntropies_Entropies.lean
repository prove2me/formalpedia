-- Prove2me | Definitions.hex_61.hex_10.Def_GenEntropies_Entropies
-- name    : GenEntropies_Entropies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:18.63463+00:00
-- url     : https://prove2.me/theorems/61107807-9cb3-5ae7-9bd8-b3f5466a8748
-- title:
--   $D^\epsilon_H$ (5) and its SDP optimality, $D_{\min}$, $D_{\max}$ and their smoothings (6)-(9), conditional entropies (10)-(14), (50), relative and von Neumann entropies
-- statement:
--   All logarithms are base 2 and all entropies take values in $[-\infty,+\infty]$.
--
--   - $\beta_\varepsilon(\rho\|\sigma)=\inf\{\operatorname{Tr}Q\sigma:0\le Q\le1,\ \operatorname{Tr}Q\rho\ge\varepsilon\}\in[0,\infty]$ ($\inf\emptyset=\infty$) and the hypothesis-testing relative entropy $D^\varepsilon_H(\rho\|\sigma)=-\log(\beta_\varepsilon(\rho\|\sigma)/\varepsilon)$ (Eq. (5)), with $-\log0=+\infty$ and $-\log\infty=-\infty$. A primal-optimal $Q$ is a feasible test minimizing $\operatorname{Tr}Q\sigma$; $(\mu,X)$ is dual feasible if $\mu\ge0$, $X\succeq0$, $\mu\rho\le\sigma+X$, and dual optimal if it maximizes $\mu-\operatorname{Tr}X/\varepsilon$ among dual feasible pairs (SDP, p. 8).
--   - $D_{\min}(\rho\|\sigma)=-\log\|\sqrt\rho\sqrt\sigma\|_1^2$ (6); $D_{\max}(\rho\|\sigma)=\inf\{\lambda\in\mathbb R:\rho\le2^\lambda\sigma\}$ (7).
--   - $\mathcal B^r(\rho)=\{\tilde\rho\in\mathcal S_\le(\mathcal H):P(\tilde\rho,\rho)\le r\}$ for any $r\ge0$; $D^r_{\min}(\rho\|\sigma)=\sup_{\tilde\rho\in\mathcal B^r(\rho)}D_{\min}(\tilde\rho\|\sigma)$ (8), $D^r_{\max}(\rho\|\sigma)=\inf_{\tilde\rho\in\mathcal B^r(\rho)}D_{\max}(\tilde\rho\|\sigma)$ (9).
--   - $H^\varepsilon_H(A|B)_\rho=-D^\varepsilon_H(\rho_{AB}\|1_A\otimes\rho_B)$ (10); $H^r_{\min}(A|B)_{\rho|\sigma}=-D^r_{\max}(\rho_{AB}\|1_A\otimes\sigma_B)$ (11); $H^r_{\max}(A|B)_{\rho|\sigma}=-D^r_{\min}(\rho_{AB}\|1_A\otimes\sigma_B)$ (12); $H^r_{\min}(A|B)_\rho=\sup_{\tilde\rho\in\mathcal B^r(\rho)}\sup_{\sigma_B\in\mathcal S_\le(\mathcal H_B)}-D_{\max}(\tilde\rho_{AB}\|1_A\otimes\sigma_B)$ (13); $H^r_{\max}(A|B)_\rho=\inf_{\tilde\rho\in\mathcal B^r(\rho)}\sup_{\sigma_B\in\mathcal S_\le(\mathcal H_B)}-D_{\min}(\tilde\rho_{AB}\|1_A\otimes\sigma_B)$ (14); $H_{\min}$, $H_{\max}$ are (13), (14) at $r=0$; $H_{\min}(A|B)_{\rho|\rho}=-D_{\max}(\rho_{AB}\|1_A\otimes\rho_B)$ (50).
--   - $D(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$ if $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, else $+\infty$; $H(\rho)=-\operatorname{Tr}\rho\log\rho$; $H(A|B)_\rho=H(\rho_{AB})-H(\rho_B)$.
--
--   **Formalization Note** The paper's min/max in (5), (7)-(9), (13)-(14) are written inf/sup; their attainment is not part of the definitions (the SDP milestone states it for (5)). The smoothing radius is unrestricted and the ball is over subnormalized states, as printed.
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Section 3, Eqs. (5)-(14), pp. 6-7; p. 8 (SDP); Eq. (50), p. 12; p. 9 (relative entropy); Eq. (1), p. 4

import Mathlib
import Definitions.hex_ed.hex_d8.Def_GenEntropies_Basic

set_option autoImplicit false

open Matrix ComplexOrder Kronecker

/-!
Relative and conditional entropies (Dupuis, Krämer, Faist, Renes, Renner, *Generalized
Entropies*, arXiv:1211.3141v2, Section 3, Eqs. (5)-(14), pp. 6-7; the relative entropy of
Proposition 3.4, p. 9; the conditional von Neumann entropy (1), p. 4; Hmin(A|B)_{ρ|ρ} of (50),
p. 12; Hmin(A) of (15), p. 7). All logarithms are base 2.

Every entropy takes values in `EReal = [-∞, +∞]`:
* `DH ε ρ σ = −log(β_ε(ρ‖σ)/ε)` with `β_ε(ρ‖σ) = min{Tr Qσ : 0 ≤ Q ≤ 1, Tr Qρ ≥ ε}` (Eq. (5));
  `β_ε` is computed in `[0, ∞]` with `inf ∅ = ∞`, so `DH = −∞` when no test is feasible
  (`ε > Tr ρ`) and `DH = +∞` when `β_ε = 0`.
* `Dmin ρ σ = −log ‖√ρ√σ‖₁²` (Eq. (6)), `+∞` when `√ρ√σ = 0`.
* `Dmax ρ σ = inf{λ ∈ ℝ : ρ ≤ 2^λ σ}` (Eq. (7)), `+∞` when no `λ` exists.
* the smoothed `DminSmooth r = sup_{ρ̃ ∈ B^r(ρ)} Dmin(ρ̃‖σ)` and `DmaxSmooth r = inf_{ρ̃ ∈ B^r(ρ)}
  Dmax(ρ̃‖σ)` (Eqs. (8)-(9)) over the purified-distance ball of subnormalized states
  `B^r(ρ) = {ρ̃ ∈ S≤(H) : P(ρ̃,ρ) ≤ r}`, with any radius `r ≥ 0` (no upper bound on `r`).
-/

namespace GenEntropies

noncomputable section

/-- `−log₂ x` on `[0, ∞]`, with `−log 0 = +∞` and `−log ∞ = −∞`. -/
def negLog2 (x : ENNReal) : EReal :=
  if x = 0 then ⊤ else if x = ⊤ then ⊥ else ((-Real.logb 2 x.toReal : ℝ) : EReal)

/-- The optimal type-II weight `β_ε(ρ‖σ) = inf{Tr Qσ : 0 ≤ Q ≤ 1, Tr Qρ ≥ ε}` in `[0, ∞]`
(`∞` when no test is feasible). -/
def betaEps {d : Type*} [Fintype d] [DecidableEq d] (ε : ℝ) (ρ σ : Matrix d d ℂ) : ENNReal :=
  sInf {v : ENNReal | ∃ Q : Matrix d d ℂ, IsTest Q ∧ ε ≤ (Q * ρ).trace.re ∧
    v = ENNReal.ofReal (Q * σ).trace.re}

/-- The hypothesis-testing relative entropy `D^ε_H(ρ‖σ)`, Eq. (5):
`2^{−D^ε_H(ρ‖σ)} = (1/ε) min{⟨Q,σ⟩ : 0 ≤ Q ≤ 1, ⟨Q,ρ⟩ ≥ ε}` (for `ε > 0`). -/
def DH {d : Type*} [Fintype d] [DecidableEq d] (ε : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  negLog2 (betaEps ε ρ σ / ENNReal.ofReal ε)

/-- Primal optimality in the SDP of `2^{−D^ε_H(ρ‖σ)}` (p. 8): `Q` is a feasible test
(`0 ≤ Q ≤ 1`, `Tr Qρ ≥ ε`) minimizing `Tr Qσ` among feasible tests. -/
def IsPrimalOpt {d : Type*} [Fintype d] [DecidableEq d] (ε : ℝ) (ρ σ Q : Matrix d d ℂ) :
    Prop :=
  IsTest Q ∧ ε ≤ (Q * ρ).trace.re ∧
    ∀ Q' : Matrix d d ℂ, IsTest Q' → ε ≤ (Q' * ρ).trace.re →
      (Q * σ).trace.re ≤ (Q' * σ).trace.re

/-- Dual feasibility in the SDP of `2^{−D^ε_H(ρ‖σ)}` (p. 8): `μ ≥ 0`, `X ≥ 0`, `μρ ≤ σ + X`. -/
def IsDualFeasible {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) (μ : ℝ)
    (X : Matrix d d ℂ) : Prop :=
  0 ≤ μ ∧ X.PosSemidef ∧ (σ + X - (μ : ℂ) • ρ).PosSemidef

/-- Dual optimality in the SDP of `2^{−D^ε_H(ρ‖σ)}` (p. 8): `(μ, X)` is dual feasible and
maximizes `μ − Tr X / ε` among dual feasible pairs. -/
def IsDualOpt {d : Type*} [Fintype d] [DecidableEq d] (ε : ℝ) (ρ σ : Matrix d d ℂ) (μ : ℝ)
    (X : Matrix d d ℂ) : Prop :=
  IsDualFeasible ρ σ μ X ∧
    ∀ (μ' : ℝ) (X' : Matrix d d ℂ), IsDualFeasible ρ σ μ' X' →
      μ' - X'.trace.re / ε ≤ μ - X.trace.re / ε

/-- The relative min-entropy, Eq. (6): `2^{−Dmin(ρ‖σ)} = ‖√ρ √σ‖₁²`. -/
def Dmin {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) : EReal :=
  negLog2 (ENNReal.ofReal (traceNorm (msqrt ρ * msqrt σ) ^ 2))

/-- The relative max-entropy, Eq. (7): `Dmax(ρ‖σ) = inf{λ ∈ ℝ : 2^λ σ ≥ ρ}` (`+∞` if no `λ`). -/
def Dmax {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) : EReal :=
  ⨅ (l : ℝ) (_ : (((2 : ℝ) ^ l : ℝ) • σ - ρ).PosSemidef), (l : EReal)

/-- The purified-distance ball `B^r(ρ) = {ρ̃ ∈ S≤(H) : P(ρ̃, ρ) ≤ r}` (p. 7). -/
def ball {d : Type*} [Fintype d] [DecidableEq d] (r : ℝ) (ρ : Matrix d d ℂ) :
    Set (Matrix d d ℂ) :=
  {ρ' | IsSubState ρ' ∧ purifiedDist ρ' ρ ≤ r}

/-- The smooth relative min-entropy, Eq. (8): `D^r_min(ρ‖σ) = max_{ρ̃ ∈ B^r(ρ)} Dmin(ρ̃‖σ)`. -/
def DminSmooth {d : Type*} [Fintype d] [DecidableEq d] (r : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  ⨆ ρ' ∈ ball r ρ, Dmin ρ' σ

/-- The smooth relative max-entropy, Eq. (9): `D^r_max(ρ‖σ) = min_{ρ̃ ∈ B^r(ρ)} Dmax(ρ̃‖σ)`. -/
def DmaxSmooth {d : Type*} [Fintype d] [DecidableEq d] (r : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  ⨅ ρ' ∈ ball r ρ, Dmax ρ' σ

/-- The hypothesis-testing conditional entropy, Eq. (10):
`H^ε_H(A|B)_ρ = −D^ε_H(ρ_AB ‖ 1_A ⊗ ρ_B)`. -/
def HH {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ε : ℝ)
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  -DH ε ρ ((1 : Matrix a a ℂ) ⊗ₖ ptraceA ρ)

/-- Eq. (11): `H^r_min(A|B)_{ρ|σ} = −D^r_max(ρ_AB ‖ 1_A ⊗ σ_B)`. -/
def HminRel {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (r : ℝ)
    (ρ : Matrix (a × b) (a × b) ℂ) (σB : Matrix b b ℂ) : EReal :=
  -DmaxSmooth r ρ ((1 : Matrix a a ℂ) ⊗ₖ σB)

/-- Eq. (12): `H^r_max(A|B)_{ρ|σ} = −D^r_min(ρ_AB ‖ 1_A ⊗ σ_B)`. -/
def HmaxRel {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (r : ℝ)
    (ρ : Matrix (a × b) (a × b) ℂ) (σB : Matrix b b ℂ) : EReal :=
  -DminSmooth r ρ ((1 : Matrix a a ℂ) ⊗ₖ σB)

/-- Eq. (13): `H^r_min(A|B)_ρ = max_{ρ̃ ∈ B^r(ρ)} max_{σ_B ∈ S≤(H_B)} −Dmax(ρ̃_AB ‖ 1_A ⊗ σ_B)`. -/
def HminSmooth {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (r : ℝ)
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨆ ρ' ∈ ball r ρ, ⨆ (σB : Matrix b b ℂ) (_ : IsSubState σB),
    -Dmax ρ' ((1 : Matrix a a ℂ) ⊗ₖ σB)

/-- Eq. (14): `H^r_max(A|B)_ρ = min_{ρ̃ ∈ B^r(ρ)} max_{σ_B ∈ S≤(H_B)} −Dmin(ρ̃_AB ‖ 1_A ⊗ σ_B)`. -/
def HmaxSmooth {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (r : ℝ)
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ ρ' ∈ ball r ρ, ⨆ (σB : Matrix b b ℂ) (_ : IsSubState σB),
    -Dmin ρ' ((1 : Matrix a a ℂ) ⊗ₖ σB)

/-- The non-smoothed conditional min-entropy `Hmin(A|B)_ρ` (Eq. (13) at `ε = 0`). -/
def Hmin {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  HminSmooth 0 ρ

/-- The non-smoothed conditional max-entropy `Hmax(A|B)_ρ` (Eq. (14) at `ε = 0`). -/
def Hmax {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  HmaxSmooth 0 ρ

/-- `Hmin(A|B)_{ρ|ρ} := −Dmax(ρ_AB ‖ 1_A ⊗ ρ_B)`, Eq. (50). -/
def HminSelf {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  -Dmax ρ ((1 : Matrix a a ℂ) ⊗ₖ ptraceA ρ)

open Classical in
/-- The quantum relative entropy `D(ρ‖σ) = Tr ρ(log ρ − log σ)` (Proposition 3.4, p. 9), `+∞`
when `supp ρ ⊄ supp σ`. -/
def relEnt {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) : EReal :=
  if SuppLE ρ σ then (((ρ * (mlog2 ρ - mlog2 σ)).trace.re : ℝ) : EReal) else ⊤

/-- The von Neumann entropy `H(ρ) = −Tr ρ log ρ`. -/
def vonNeumann {d : Type*} [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) : ℝ :=
  -(ρ * mlog2 ρ).trace.re

/-- The conditional von Neumann entropy `H(A|B)_ρ = H(ρ_AB) − H(ρ_B)`, Eq. (1). -/
def condVN {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  vonNeumann ρ - vonNeumann (ptraceA ρ)

end

end GenEntropies


