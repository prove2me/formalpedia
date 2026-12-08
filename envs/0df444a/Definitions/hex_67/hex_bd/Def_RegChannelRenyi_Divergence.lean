-- Prove2me | Definitions.hex_67.hex_bd.Def_RegChannelRenyi_Divergence
-- name    : RegChannelRenyi_Divergence
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:13.504217+00:00
-- url     : https://prove2.me/theorems/67bd7cad-bdad-555a-9a72-03646c7055f5
-- title:
--   Sandwiched Rényi divergence (4), relative entropy, D_max (5), measured Rényi divergence (6), fidelity, purified distance and smooth max-relative entropy (10)
-- statement:
--   For a density matrix $\rho$ and $\sigma\ge0$ (not necessarily normalized), with values in $[-\infty,+\infty]$ and natural logarithms:
--
--   - $D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\operatorname{tr}[(\sigma^{\frac{1-\alpha}{2\alpha}}\rho\,\sigma^{\frac{1-\alpha}{2\alpha}})^\alpha]$ for $\alpha>1$ if $\rho\ll\sigma$ and $+\infty$ otherwise (4); for $\alpha\in[\frac12,1)$ the same formula (no support condition) and $+\infty$ if the trace vanishes ([35], used for Equation (3)).
--   - $D(\rho\|\sigma)=\operatorname{tr}[\rho(\log\rho-\log\sigma)]$ if $\rho\ll\sigma$, else $+\infty$; the convention $D_1:=D$.
--   - $D_{\max}(X\|Y)=\inf\{\lambda\in\mathbb R: X\le e^\lambda Y\}$ (5), also for unnormalized positive semidefinite $X,Y$.
--   - $D_{\alpha,M}(\rho\|\sigma)=\sup_M D_\alpha(M(\rho)\|M(\sigma))$ over POVM channels $M(\rho)=\sum_i\operatorname{tr}[P_i\rho]|i\rangle\langle i|$ with finitely many outcomes (6); $D_{1,M}=D_M$.
--   - $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1^2$, $P(\rho,\sigma)=\sqrt{1-F(\rho,\sigma)}$, and $D^\varepsilon_{\max}(\rho\|\sigma)=\inf\{D_{\max}(\rho'\|\sigma):\rho'\in S(H),\ P(\rho,\rho')\le\varepsilon\}$ (10).
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Equations (4)-(6), p. 2; Equation (10), p. 3

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap

noncomputable section

open Classical

/-!
State divergences (Schmitt–Sutter, arXiv:2609.29885v1, Section 2, Equations (4)-(6) and (10),
pp. 2-3). All logarithms are natural; all values are in `EReal` (`+∞ = ⊤`).

* `sandwiched α ρ σ` is Equation (4): for `α > 1`,
  `D_α(ρ‖σ) = (1/(α−1)) log tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]` if `ρ ≪ σ` and `+∞` otherwise.
  For `α ∈ [1/2, 1)` (used by Equation (3), the paper's family `α ∈ [1/2, ∞)` of [35]) the same
  formula without support condition, and `+∞` when the trace vanishes.  The second argument
  `σ ≥ 0` need not be normalized.
* `relEnt ρ σ = tr[ρ(log ρ − log σ)]` if `ρ ≪ σ`, else `+∞`.
* `renyiDiv α` is `D_α` with the convention `D_1 = D` (the limit `α → 1`, p. 2).
* `dmax X Y = inf{λ ∈ ℝ : X ≤ e^λ Y}` (5), also for unnormalized positive semidefinite pairs.
* `measured α ρ σ = sup_M D_α(M(ρ)‖M(σ))` (6) over finite-outcome POVMs `M`; `α = 1` gives `D_M`.
* `smoothDmax ε ρ σ = inf_{ρ' ∈ B^ε(ρ)} D_max(ρ'‖σ)` (10) with the purified-distance ball over
  normalized states.
-/

namespace RegChannelRenyi

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The trace functional `Q_α(ρ‖σ) = tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]` of Equation (4). -/
def sandwichedTrace (α : ℝ) (ρ σ : Matrix d d ℂ) : ℝ :=
  (mpow (mpow σ ((1 - α) / (2 * α)) * ρ * mpow σ ((1 - α) / (2 * α))) α).trace.re

/-- Sandwiched Rényi divergence `D_α(ρ‖σ)`, Equation (4) (`α > 1`), extended to `α ∈ [1/2,1)`
as in [35]. -/
def sandwiched (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  if (1 < α ∧ ¬ SuppLE ρ σ) ∨ sandwichedTrace α ρ σ = 0 then ⊤
  else ((Real.log (sandwichedTrace α ρ σ) / (α - 1) : ℝ) : EReal)

/-- Umegaki relative entropy `D(ρ‖σ) = tr[ρ(log ρ − log σ)]` if `ρ ≪ σ`, else `+∞`. -/
def relEnt (ρ σ : Matrix d d ℂ) : EReal :=
  if SuppLE ρ σ then (((ρ * (mlog ρ - mlog σ)).trace.re : ℝ) : EReal) else ⊤

/-- `D_α` with `D_1 := D` (relative entropy). -/
def renyiDiv (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  if α = 1 then relEnt ρ σ else sandwiched α ρ σ

/-- Max-relative entropy `D_max(X‖Y) = inf{λ ∈ ℝ : X ≤ e^λ Y}`, Equation (5) (`inf ∅ = +∞`). -/
def dmax (X Y : Matrix d d ℂ) : EReal :=
  ⨅ (l : ℝ) (_ : (Real.exp l • Y - X).PosSemidef), (l : EReal)

/-- A POVM with `m` outcomes: positive semidefinite effects summing to the identity. -/
def IsPOVM {m : ℕ} (P : Fin m → Matrix d d ℂ) : Prop :=
  (∀ i, (P i).PosSemidef) ∧ ∑ i, P i = 1

/-- The POVM channel `M(ρ) = Σ_i tr[P_i ρ] |i⟩⟨i|`. -/
def povmOut {m : ℕ} (P : Fin m → Matrix d d ℂ) (ρ : Matrix d d ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun i => (P i * ρ).trace

/-- Measured Rényi divergence `D_{α,M}(ρ‖σ) = sup_M D_α(M(ρ)‖M(σ))`, Equation (6); for `α = 1`
the measured relative entropy `D_M`. -/
def measured (α : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  ⨆ (m : ℕ) (P : Fin m → Matrix d d ℂ) (_ : IsPOVM P), renyiDiv α (povmOut P ρ) (povmOut P σ)

/-- Fidelity `F(ρ,σ) = ‖√ρ √σ‖₁²`. -/
def fidelity (ρ σ : Matrix d d ℂ) : ℝ :=
  traceNorm (msqrt ρ * msqrt σ) ^ 2

/-- Purified distance `P(ρ,σ) = √(1 − F(ρ,σ))`. -/
def purifiedDist (ρ σ : Matrix d d ℂ) : ℝ :=
  Real.sqrt (1 - fidelity ρ σ)

/-- Smooth max-relative entropy `D^ε_max(ρ‖σ) = inf_{ρ' ∈ B^ε(ρ)} D_max(ρ'‖σ)`, Equation (10),
with `B^ε(ρ) = {ρ' ∈ S(H) : P(ρ,ρ') ≤ ε}`. -/
def smoothDmax (ε : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  ⨅ (ρ' : Matrix d d ℂ) (_ : IsDensity ρ' ∧ purifiedDist ρ ρ' ≤ ε), dmax ρ' σ

end RegChannelRenyi


