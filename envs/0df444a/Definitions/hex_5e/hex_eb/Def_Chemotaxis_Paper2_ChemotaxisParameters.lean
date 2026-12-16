-- Prove2me | Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
-- name    : Chemotaxis_Paper2_ChemotaxisParameters
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:24.389959+00:00
-- url     : https://prove2.me/theorems/5eeb77c3-524e-5a10-a7ad-48a69f609f52
-- title:
--   Chemotaxis parameters and exponent-dependent factors
-- statement:
--   The parameter collection consists of a positive integer dimension $N$, strictly positive real exponents $\alpha$ and $\gamma$, strictly positive real parameters $m$, $\mu$ and $\nu$, nonnegative real parameters $a$, $b$ and $\beta$, and an unrestricted real coefficient $\chi_0$. Two scalar functions of a real argument $r$ are defined by
--   $$
--   \left(\frac{r}{1+r}\right)^{1+r}
--   \qquad\text{and}\qquad
--   r^r(1+r)^{-(1+r)}.
--   $$
--
--   The parameter collection records the admissibility conditions for the chemotaxis model, while the scalar functions specify the two numerical factors associated with its exponent $\beta$.
-- source:
--   Chemotaxis/Paper2/ChemotaxisParameters.lean, lines 11-33, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper2
noncomputable section
structure CM2Params where
  N : ℕ
  hN : 0 < N
  α : ℝ
  γ : ℝ
  m : ℝ
  μ : ℝ
  ν : ℝ
  χ₀ : ℝ
  a : ℝ
  b : ℝ
  β : ℝ
  hα : 0 < α
  hγ : 0 < γ
  hm : 0 < m
  hμ : 0 < μ
  hν : 0 < ν
  ha : 0 ≤ a
  hb : 0 ≤ b
  hβ : 0 ≤ β
def Psi_beta (β : ℝ) : ℝ := (β / (1 + β)) ^ (1 + β)
def Theta_beta (β : ℝ) : ℝ := β ^ β * (1 + β) ^ (-(1 + β))
end
end Chemotaxis.Paper2
end


