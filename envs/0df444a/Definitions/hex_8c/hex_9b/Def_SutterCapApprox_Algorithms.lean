-- Prove2me | Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
-- name    : SutterCapApprox_Algorithms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:49.706523+00:00
-- url     : https://prove2.me/theorems/8c9b42ca-f5a5-5b8a-87af-fa47ddd81958
-- title:
--   Algorithm 1 (Nesterov's optimal scheme), Algorithm 2 (inexact gradients) and the primal average $\hat p$ of (15)
-- statement:
--   Algorithm 1 (p. 7) for a gradient map $g$ on $H^M$, constant $L$ and radius $r$ of $\Lambda$, started at any $\lambda_0\in H^M$: for $m\ge0$,
--   $$y_m=\pi_\Lambda\big(-\tfrac1Lg(\lambda_m)+\lambda_m\big),\quad z_m=\pi_\Lambda\Big(-\tfrac1{2L}\sum_{i=0}^m\tfrac{i+1}2g(\lambda_i)\Big),\quad\lambda_{m+1}=\tfrac2{m+3}z_m+\tfrac{m+1}{m+3}y_m.$$
--   The printed Step 2 reads $\pi_\Lambda(-\frac1{L_\nu}(\nabla F(\lambda_m)+\nabla G_\nu(\lambda_m))+\lambda_k)$; $\lambda_k$ is read $\lambda_m$ (the loop index; Nesterov's scheme [6]).
--
--   Algorithm 2 (p. 16): $\lambda_{m+1}=\pi_\Lambda(-\frac1Lg(\lambda_m)+\lambda_m)$ with $g=\nabla F+\nabla\tilde G_\nu$.
--
--   For the discrete problem (14) Algorithm 1 uses $g=\nabla F+\nabla G_\nu$, $L=L_\nu=2+1/\nu$; after $k$ iterations $\hat\lambda=y_k$ and $\hat p=\sum_{i=0}^k\frac{2(i+1)}{(k+1)(k+2)}p_\nu(\lambda_i)$ (15).
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Algorithm 1 and Theorem 2.11, p. 7; Algorithm 2, p. 16

import Mathlib
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete

set_option autoImplicit false

/-!
# Algorithm 1 (Nesterov's optimal scheme) and Algorithm 2 (inexact gradients)

D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, *Efficient Approximation of Quantum
Channel Capacities*, arXiv:1407.8202v1, Algorithm 1 (p. 7), Theorem 2.11 (p. 7), Algorithm 2
(p. 16).

Both schemes are written for an arbitrary gradient map `g : H^M → H^M` (in the paper
`g = ∇F + ∇G_ν` for Algorithm 1, `g = ∇F + ∇̃G_ν` for Algorithm 2), Lipschitz constant
`L = L_ν = 2 + 1/ν` and radius `r` of the ball `Λ`.

Algorithm 1, for `m ≥ 0`:
* Step 1: `g_m = ∇F(λ_m) + ∇G_ν(λ_m)`;
* Step 2: `y_m = π_Λ(−g_m / L_ν + λ_m)` (the printed `+ λ_k` is read `+ λ_m`);
* Step 3: `z_m = π_Λ(−(1/(2L_ν)) ∑_{i=0}^m ((i+1)/2) g_i)`;
* Step 4: `λ_{m+1} = (2/(m+3)) z_m + ((m+1)/(m+3)) y_m`.

The state carried from step `m` to `m + 1` is `(λ_m, ∑_{i<m} ((i+1)/2) g_i)`.
-/

noncomputable section

namespace SutterCapApprox

open Matrix

variable {M : ℕ}

/-- The state `(λ_m, ∑_{i<m} ((i+1)/2) g_i)` of Algorithm 1 started at `λ₀`. -/
def alg1State (g : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ) (L r : ℝ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) : ℕ → Matrix (Fin M) (Fin M) ℂ × Matrix (Fin M) (Fin M) ℂ
  | 0 => (lam0, 0)
  | m + 1 =>
    let lam := (alg1State g L r lam0 m).1
    let acc := (alg1State g L r lam0 m).2 + (((m : ℝ) + 1) / 2) • g lam
    let y := projBall r (-(1 / L) • g lam + lam)
    let z := projBall r (-(1 / (2 * L)) • acc)
    ((2 / ((m : ℝ) + 3)) • z + (((m : ℝ) + 1) / ((m : ℝ) + 3)) • y, acc)

/-- The iterate `λ_m` of Algorithm 1. -/
def alg1Lam (g : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ) (L r : ℝ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (m : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  (alg1State g L r lam0 m).1

/-- The point `y_m = π_Λ(−g(λ_m)/L + λ_m)` of Step 2 of Algorithm 1. -/
def alg1Y (g : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ) (L r : ℝ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (m : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  projBall r (-(1 / L) • g (alg1Lam g L r lam0 m) + alg1Lam g L r lam0 m)

/-- The iterate `λ_m` of Algorithm 2 (p. 16): `λ_{m+1} = π_Λ(−(1/L) g(λ_m) + λ_m)`. -/
def alg2Lam (g : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ) (L r : ℝ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) : ℕ → Matrix (Fin M) (Fin M) ℂ
  | 0 => lam0
  | m + 1 => projBall r (-(1 / L) • g (alg2Lam g L r lam0 m) + alg2Lam g L r lam0 m)

/-- The weights `2(i+1)/((k+1)(k+2))`, `i = 0, …, k`, of the primal average (15) and (35). -/
def avgWeight (k i : ℕ) : ℝ :=
  2 * ((i : ℝ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))

variable {N : ℕ}

/-- Algorithm 1 for the discrete problem (14): gradient `∇F + ∇G_ν`, `L_ν = 2 + 1/ν`. -/
def discLam (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S ν r : ℝ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (m : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  alg1Lam (fun lam => gradF lam + gradGnu ρ s S ν lam) (2 + 1 / ν) r lam0 m

/-- `λ̂ = y_k` of (15) for the discrete problem. -/
def discLamHat (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S ν r : ℝ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (k : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  alg1Y (fun lam => gradF lam + gradGnu ρ s S ν lam) (2 + 1 / ν) r lam0 k

/-- `p̂ = ∑_{i=0}^k (2(i+1)/((k+1)(k+2))) p_ν(λ_i)` of (15). -/
def discPHat (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S ν r : ℝ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (k : ℕ) : Fin N → ℝ :=
  ∑ i ∈ Finset.range (k + 1), avgWeight k i • pnu ρ s S ν (discLam ρ s S ν r lam0 i)

end SutterCapApprox


