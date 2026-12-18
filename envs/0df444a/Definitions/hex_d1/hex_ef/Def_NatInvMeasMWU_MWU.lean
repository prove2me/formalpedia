-- Prove2me | Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU
-- name    : NatInvMeasMWU_MWU
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:10.015691+00:00
-- url     : https://prove2.me/theorems/d1ef5dd1-ad9d-55a8-99b9-b8ef65a70466
-- title:
--   The MWU map, its conjugate map, critical points, strategy costs and regret
-- statement:
--   The MWU map $f_{MW}(x)=x/(x+(1-x)e^{a(x-b)})$ (MW), which maps $[0,1]$ into itself (proved), and its restriction to $[0,1]$; the conjugate map $F(y)=y+b-1/(e^{-ay}+1)$ (12); the critical points $c_{l,r}=\tfrac12\mp\sqrt{1/4-1/a}$ of $f_{MW}$ and their images $y_l,y_r$ under the conjugacy $y=\tfrac1a\ln\frac{x}{1-x}$, together with the fixed point $y_f=\tfrac1a\ln\frac{b}{1-b}$; the strategy costs $c(1)(x)=(1-b)Nx$, $c(2)(x)=bN(1-x)$ of (10) with $\alpha=1-b$, $\beta=b$; the MWU trajectory $x_1=x$, $x_{n+1}=f_{MW}(x_n)$; and the expected regret $R_T=\sum_{n=1}^T\big(x_nc_n(1)+(1-x_n)c_n(2)\big)-\min_{a\in\{1,2\}}\sum_{n=1}^Tc_n(a)$.
-- source:
--   arXiv:2607.21805v1, Section 5.1, pp. 8–9 (PDF 9–10), equations (10), (MW), (12); Section 5.5.2, p. 17 (PDF 18)

import Mathlib

set_option autoImplicit false

open Set

namespace NatInvMeasMWU

/-- The MWU map `f_MW(x) = x / (x + (1 − x) exp(a(x − b)))` (equation (MW), p. 8 (PDF 9)),
with `a = N ln(1/(1−ε)) > 0` and `b = β ∈ (0,1)`. On `[0,1]` the denominator is positive. -/
noncomputable def fMW (a b : ℝ) (x : ℝ) : ℝ :=
  x / (x + (1 - x) * Real.exp (a * (x - b)))

/-- `f_MW` maps `[0,1]` into itself, for all real `a, b`. -/
theorem fMW_mapsTo (a b : ℝ) : MapsTo (fMW a b) unitInterval unitInterval := by
  intro x hx
  obtain ⟨h0, h1⟩ := hx
  have hE : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
  have hT : 0 ≤ (1 - x) * Real.exp (a * (x - b)) := mul_nonneg (by linarith) hE.le
  have hD : 0 < x + (1 - x) * Real.exp (a * (x - b)) := by
    rcases eq_or_lt_of_le h0 with h | h
    · subst h; simpa using Real.exp_pos (a * (0 - b))
    · linarith
  refine ⟨div_nonneg h0 hD.le, ?_⟩
  show x / (x + (1 - x) * Real.exp (a * (x - b))) ≤ 1
  rw [div_le_one hD]
  linarith

/-- The MWU dynamical system `([0,1], f_MW)` as a self-map of the unit interval. -/
noncomputable def fMWI (a b : ℝ) : unitInterval → unitInterval :=
  (fMW_mapsTo a b).restrict (fMW a b) unitInterval unitInterval

/-- The conjugate map `F(y) = y + b − 1/(e^{−ay} + 1)` on `ℝ` (equation (12), p. 9 (PDF 10)),
conjugate to `f_MW` on `(0,1)` through `y = (1/a) ln(x/(1−x))`. -/
noncomputable def Fconj (a b : ℝ) (y : ℝ) : ℝ :=
  y + b - 1 / (Real.exp (-a * y) + 1)

/-- The left critical point `c_l = 1/2 − √(1/4 − 1/a)` of `f_MW` for `a > 4` (p. 8 (PDF 9)). -/
noncomputable def critL (a : ℝ) : ℝ := 1 / 2 - Real.sqrt (1 / 4 - 1 / a)

/-- The right critical point `c_r = 1/2 + √(1/4 − 1/a)` of `f_MW` for `a > 4` (p. 8 (PDF 9)). -/
noncomputable def critR (a : ℝ) : ℝ := 1 / 2 + Real.sqrt (1 / 4 - 1 / a)

/-- The conjugacy `x ↦ y = (1/a) ln(x/(1−x))` from `(0,1)` to `ℝ` (p. 8 (PDF 9)). -/
noncomputable def toY (a x : ℝ) : ℝ := (1 / a) * Real.log (x / (1 - x))

/-- The left critical point `y_l` of `F` (p. 9 (PDF 10)): the image of `c_l` under the conjugacy;
for `a > 4` it is the smaller of the two zeros of `F'(y) = 1 − a e^{−ay}/(e^{−ay}+1)²`. -/
noncomputable def yl (a : ℝ) : ℝ := toY a (critL a)

/-- The right critical point `y_r` of `F` (p. 9 (PDF 10)), the image of `c_r`. -/
noncomputable def yr (a : ℝ) : ℝ := toY a (critR a)

/-- The fixed point `y_f = (1/a) ln(b/(1−b))` of `F` (p. 9 (PDF 10)), the image of the interior
fixed point (Nash equilibrium) `b` of `f_MW`. -/
noncomputable def yf (a b : ℝ) : ℝ := toY a b

/-- Cost of strategy 1 when a fraction `x` of a population of size `N` plays it:
`c(1) = α N x` with `α = 1 − β = 1 − b` (equation (10), p. 8 (PDF 9)). -/
def cost1 (N b x : ℝ) : ℝ := (1 - b) * N * x

/-- Cost of strategy 2: `c(2) = β N (1 − x)` with `β = b` (equation (10), p. 8 (PDF 9)). -/
def cost2 (N b x : ℝ) : ℝ := b * N * (1 - x)

/-- The MWU trajectory started at `x`: `mwuTraj a b x n = f_MW^n(x)`. In the paper's notation of
Section 5.5.2 (p. 17 (PDF 18)), `x_{n+1} = mwuTraj a b x n`, so `x_1 = x`. -/
noncomputable def mwuTraj (a b x : ℝ) (n : ℕ) : ℝ := (fMW a b)^[n] x

/-- The (expected) regret of MWU play over `T` rounds (Section 5.5.2, p. 17 (PDF 18)):
`R_T = ∑_{n=1}^{T} (x_n c_n(1) + (1 − x_n) c_n(2)) − min_{a ∈ {1,2}} ∑_{n=1}^{T} c_n(a)`, with the
cost vector `c_n = (c(1)(x_n), c(2)(x_n))` of round `n` and `x_1 = x`. The Lean sum over
`n ∈ range T` runs over `x_1, …, x_T` (`x_{n+1} = mwuTraj a b x n`). -/
noncomputable def regret (N a b x : ℝ) (T : ℕ) : ℝ :=
  (∑ n ∈ Finset.range T,
      (mwuTraj a b x n * cost1 N b (mwuTraj a b x n) +
        (1 - mwuTraj a b x n) * cost2 N b (mwuTraj a b x n))) -
    min (∑ n ∈ Finset.range T, cost1 N b (mwuTraj a b x n))
      (∑ n ∈ Finset.range T, cost2 N b (mwuTraj a b x n))

end NatInvMeasMWU


