-- Prove2me | Definitions.hex_a9.hex_0e.Def_SanderAblinPeyre2022_Defs
-- name    : SanderAblinPeyre2022_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:29:30.454778+00:00
-- url     : https://prove2.me/theorems/a90ee604-d5e7-5616-9c19-c438b6a7a271
-- title:
--   The ResNet as an Euler scheme, and the weight-interpolated residual
-- statement:
--   Over a real normed space $E$: `euler φ x0 N` is the sequence $x_0$, $x_{n+1}=x_n+\frac1N\varphi(x_n,\frac nN)$ (the ResNet of eq. (1) with $\varphi(\cdot,n/N)=f(\cdot,\theta_n)$, i.e. the Euler scheme for eq. (2) with step $1/N$). `wInterp N s` $=(2Ns-(2\lfloor Ns\rfloor+1))^2$, the weight-interpolated residual of the second example on p. 4.
-- source:
--   M. E. Sander, P. Ablin, G. Peyre, Do Residual Neural Networks discretize Neural Ordinary Differential Equations?, NeurIPS 2022, arXiv:2205.14612v2, Section 3.1, eq. (1)-(2), p. 4

import Mathlib

namespace SanderAblinPeyre2022

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ResNet of depth `N` (eq. (1)), i.e. the Euler scheme for eq. (2) with step `1/N`:
`x_{n+1} = x_n + (1/N) φ(x_n, n/N)`. -/
noncomputable def euler (φ : E → ℝ → E) (x0 : E) (N : ℕ) : ℕ → E
  | 0 => x0
  | n + 1 => euler φ x0 N n + (1 / (N : ℝ)) • φ (euler φ x0 N n) ((n : ℝ) / N)

/-- The weight-interpolated residual of the second negative example (p. 4):
`φ(·, s) = (2Ns - (2n + 1))²` on `[n/N, (n+1)/N]`, written with `n = ⌊N s⌋`. -/
noncomputable def wInterp (N : ℕ) (s : ℝ) : ℝ := (2 * N * s - (2 * ⌊(N : ℝ) * s⌋ + 1)) ^ 2

end SanderAblinPeyre2022


