-- Prove2me | Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler
-- name    : GaussProcSparsify_Optimal_Euler
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:48.395999+00:00
-- url     : https://prove2.me/theorems/b5ec58c5-3b3a-53fe-8029-4cd45dbea7b7
-- title:
--   Log-sum-exp, softmax weights and tilted drift (Euler scheme for the shift ODE)
-- statement:
--   Three auxiliary objects used to discretize the shift ODE in the proof of Lemma 11 (PDF pp. 13–16).
--
--   1. **Log-sum-exp.** For a finite index set $I$, an inverse temperature $\beta>0$ and $x\in\mathbb R^I$,
--   $$\operatorname{lse}_\beta(x)=\frac1\beta\log\sum_{i\in I}e^{\beta x_i}.$$
--   The softmax $H_\theta$ of equation (10) is $\operatorname{lse}_\beta$ applied to the affine values $g\cdot v_t(\theta)+a_t(\theta)$.
--
--   2. **Softmax weights of affine pieces.** For points $p_r\in\mathbb R^n$ and shifts $\alpha_r\in\mathbb R$ ($r\in I$),
--   $$\omega_i(g)=\frac{\exp\big(\beta(g\cdot p_i+\alpha_i)\big)}{\sum_{r\in I}\exp\big(\beta(g\cdot p_r+\alpha_r)\big)},\qquad g\in\mathbb R^n .$$
--   These are the weights $\omega^{\theta,\alpha}_t$ of PDF p. 13 with the time frozen.
--
--   3. **Tilted mean (drift).** For residual directions $u_i\in\mathbb R^n$,
--   $$m_i=\frac{\mathbb E_{g\sim N(0,I_n)}\big[\omega_i(g)\,(g\cdot u_i)\big]}{\mathbb E_{g\sim N(0,I_n)}\big[\omega_i(g)\big]},$$
--   the mean of $g\cdot u_i$ under the probability measure $d\mu_i\propto\omega_i\,d\gamma_n$; this is $m_t(\theta,\alpha)$ of PDF p. 13, the right-hand side of the shift ODE (14).
--
--   **Formalization Note** The Gaussian expectation uses `gaussian n = stdGaussian (Vec n)`; the drift is a quotient of Bochner integrals (the denominator is positive for these weights).
-- source:
--   Nadimpalli, Optimal Sparsification of Gaussian Processes (STOC 2027 #163), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/163.pdf, PDF pp. 13-15, eq. (10), weights omega^{theta,alpha}_t, rho_t, m_t and ODE (14)

import Mathlib
import Definitions.hex_87.hex_de.Def_GaussProcSparsify_Optimal_Gaussian

open MeasureTheory

namespace GaussProcSparsify.Optimal.Euler

/-- Log-sum-exp (soft maximum) at inverse temperature `β`:
`lse β x = (1/β) log ∑ᵢ exp(β xᵢ)`; cf. the softmax `H_θ` of (10), PDF p. 14. -/
noncomputable def lse {ι : Type} [Fintype ι] (β : ℝ) (x : ι → ℝ) : ℝ :=
  Real.log (∑ i, Real.exp (β * x i)) / β

/-- Softmax weight `ω_i(g)` of the affine pieces `g ↦ ⟨g, p r⟩ + α r` (frozen time and shift),
PDF p. 13. -/
noncomputable def affWeight {n : ℕ} {ι : Type} [Fintype ι] (β : ℝ) (p : ι → Vec n)
    (α : ι → ℝ) (i : ι) (g : Vec n) : ℝ :=
  Real.exp (β * (inner ℝ g (p i) + α i)) /
    ∑ r, Real.exp (β * (inner ℝ g (p r) + α r))

/-- The tilted mean `m_i = E_γ[ω_i(g) ⟨g, u_i⟩] / E_γ[ω_i(g)]` driving the shift ODE (14),
PDF pp. 13–14. -/
noncomputable def drift {n : ℕ} {ι : Type} [Fintype ι] (β : ℝ) (p : ι → Vec n) (α : ι → ℝ)
    (u : ι → Vec n) (i : ι) : ℝ :=
  (∫ g, affWeight β p α i g * inner ℝ g (u i) ∂gaussian n) /
    ∫ g, affWeight β p α i g ∂gaussian n

end GaussProcSparsify.Optimal.Euler


