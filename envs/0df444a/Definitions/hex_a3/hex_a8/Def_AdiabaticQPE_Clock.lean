-- Prove2me | Definitions.hex_a3.hex_a8.Def_AdiabaticQPE_Clock
-- name    : AdiabaticQPE_Clock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:20.34932+00:00
-- url     : https://prove2.me/theorems/a3a80a0b-078e-525d-a093-8dc3885fd883
-- title:
--   Denjoy–Carleman clock $F_q$ (Eq. (14))
-- statement:
--   Fix $q>1$. A function $F:[0,1]\to[0,1]$ is an admissible **Denjoy–Carleman clock** if it is $C^\infty$ and monotone on $[0,1]$, there is $u_0>0$ with $F(u)=0$ for $u\in[0,u_0]$ and $F(u)=1$ for $u\in[1-u_0,1]$, and there are constants $C_F,R_F>0$ with
--   $$
--   \|F^{(n)}\|_{\infty}\le C_F\,R_F^{\,n}\,n!\,[\log(n+e)]^{qn}=C_FR_F^{\,n}M_n,\qquad n\ge1,
--   $$
--   the supremum over $[0,1]$ (Eq. (14)).
--
--   The clock reparametrizes the Roland–Cerf schedule; its flatness at both ends and the Denjoy–Carleman bounds are what make the diabatic leakage near-exponentially small. Lemma 2 constructs such a clock with $u_0=1/4$.
--
--   **Formalization Note** $F$ is a real function on $\mathbb R$; only its values on $[0,1]$ enter, and derivatives are taken within $[0,1]$.
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Eq. (14), p. 3

import Mathlib
import Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic

open scoped ContDiff

namespace AdiabaticQPE

/-- **Denjoy–Carleman clock** (Eq. (14), p. 3). For `q > 1`, `F : [0, 1] → [0, 1]` is an
admissible clock if it is `C^∞` on `[0, 1]`, monotone, `F = 0` on `[0, u₀]` and `F = 1` on
`[1 − u₀, 1]` for some `u₀ > 0` ("near 0", "near 1"), and there are `C_F, R_F > 0` with
`‖F^{(n)}‖_{∞,[0,1]} ≤ C_F R_F^n n! [log(n + e)]^{q n}` for every `n ≥ 1`.
Derivatives are taken within `[0, 1]` (one-sided at the ends). Lemma 2 constructs such a clock
with `u₀ = 1/4`. -/
def IsDCClock (q : ℝ) (F : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ F (Set.Icc 0 1) ∧
  MonotoneOn F (Set.Icc 0 1) ∧
  (∃ u₀ : ℝ, 0 < u₀ ∧ (∀ u ∈ Set.Icc (0 : ℝ) u₀, F u = 0) ∧
    ∀ u ∈ Set.Icc (1 - u₀) 1, F u = 1) ∧
  ∃ CF RF : ℝ, 0 < CF ∧ 0 < RF ∧ ∀ n : ℕ, 1 ≤ n → ∀ u ∈ Set.Icc (0 : ℝ) 1,
    |iteratedDerivWithin n F (Set.Icc 0 1) u| ≤ CF * RF ^ n * Mw q n

end AdiabaticQPE


