-- Prove2me | Definitions.hex_bf.hex_f4.Def_StratMisrep_Lemma10Params
-- name    : StratMisrep_Lemma10Params
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:11.397786+00:00
-- url     : https://prove2.me/theorems/bff490db-5d75-5e8a-ae95-20fa6619efcd
-- title:
--   $\tilde\theta^{(1)}$ and the constants $\epsilon_0,\epsilon_1,\epsilon_2$ of the proof of Lemma 10
-- statement:
--   $\tilde\theta^{(1)} = \theta_c - \epsilon_0 - \sqrt{8\epsilon_0\bar\beta_1/(\eta\underline\beta_1)}$. The constants of the proof of Lemma 10 are $\epsilon_0, \epsilon_1, \epsilon_2 > 0$ with
--   $$\epsilon_0 \le \min\Big\{\tfrac{\underline\beta_1}{10\eta\bar\beta_1}, \epsilon_2^4\Big\},\quad \epsilon_0 + 2\sqrt{\tfrac{8\epsilon_0\bar\beta_1}{\eta\underline\beta_1}} \le \epsilon_2,\quad \epsilon_1 \le \min\{0.01, \epsilon_2^4\},\quad \epsilon_2 < \tfrac{\underline\beta_1}{10\eta\bar\beta_1},$$
--   $$\alpha\bar\beta_1\Big((\epsilon_2+\epsilon_0)^2\tfrac{\bar\beta_1}{\underline\beta_1} + \epsilon_0 + \epsilon_2\Big)^2 < \frac{1}{2\eta}(1-\alpha)\Big(\eta\Big(\epsilon_2 - \epsilon_0 - \sqrt{\tfrac{8\epsilon_0\bar\beta_1}{\eta\underline\beta_1}}\Big) - \epsilon_1\Big).$$
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Section D, p. 37 and p. 39

import Mathlib

namespace StratMisrep

/-- The type **`θ̃⁽¹⁾ = θ_c − ϵ₀ − √(8ϵ₀β̄₁/(ηβ̲₁))`** (arXiv:2603.04173v1, Section D, p. 37). -/
noncomputable def thetaTilde1 (η b1lo b1hi θc ε0 : ℝ) : ℝ :=
  θc - ε0 - Real.sqrt (8 * ε0 * b1hi / (η * b1lo))

/-- The **constants of the proof of Lemma 10** (p. 39): `ϵ₀, ϵ₁, ϵ₂ > 0` with
`ϵ₀ ≤ min{β̲₁/(10η·β̄₁), ϵ₂⁴}`, `ϵ₀ + 2√(8ϵ₀β̄₁/(ηβ̲₁)) ≤ ϵ₂`, `ϵ₁ ≤ min{0.01, ϵ₂⁴}`,
`ϵ₂ < β̲₁/(10η·β̄₁)` and
`αβ̄₁·((ϵ₂ + ϵ₀)²·β̄₁/β̲₁ + ϵ₀ + ϵ₂)² < (1/(2η))(1 − α)·(η(ϵ₂ − ϵ₀ − √(8ϵ₀β̄₁/(ηβ̲₁))) − ϵ₁)`. -/
def Lemma10Consts (η α b1lo b1hi ε0 ε1 ε2 : ℝ) : Prop :=
  0 < ε0 ∧ ε0 ≤ min (b1lo / (10 * η * b1hi)) (ε2 ^ 4) ∧
    ε0 + 2 * Real.sqrt (8 * ε0 * b1hi / (η * b1lo)) ≤ ε2 ∧
    0 < ε1 ∧ ε1 ≤ min (0.01 : ℝ) (ε2 ^ 4) ∧
    0 < ε2 ∧ ε2 < b1lo / (10 * η * b1hi) ∧
    α * b1hi * ((ε2 + ε0) ^ 2 * (b1hi / b1lo) + ε0 + ε2) ^ 2 <
      1 / (2 * η) * (1 - α) * (η * (ε2 - ε0 - Real.sqrt (8 * ε0 * b1hi / (η * b1lo))) - ε1)

end StratMisrep


