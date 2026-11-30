-- Prove2me | Definitions.hex_a5.hex_ae.Def_DRSB_Defs
-- name    : DRSB_Defs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:33.192839+00:00
-- url     : https://prove2.me/theorems/a5ae0bbb-0e49-56f7-9996-abcee0f256fc
-- title:
--   Auxiliary functions for the second-best value
-- statement:
--   The constants $\rho=rp/(r+p)$, $p/(r+p)$, the multiplier integrand $w(s,e)=-\big((r+p)e/\bar\mu+p\delta(T-s)\big)^+$ (for $\delta<0$, $e>0$), the effort-scaling rate $k=wu/e$, the pointwise integrand $\Psi$, dyadic cell indices and step functions, and the producer's running objective under a step contract.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_c1.hex_20.Def_DRSB_Base
import Definitions.hex_68.hex_d7.Def_DemandResponse_SecondBest_ClosedForm
import Definitions.hex_af.hex_0c.Def_DemandResponse_SecondBest_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.SecondBest
namespace DRX
variable {N d : ℕ}
noncomputable def rho (P : Params N d) : ℝ := P.r * P.p / (P.r + P.p)
noncomputable def bco (P : Params N d) : ℝ := P.p / (P.r + P.p)
noncomputable def wfun (P : Params N d) (s e : ℝ) : ℝ :=
  if delta P < 0 ∧ 0 < e then
    -max 0 ((P.r + P.p) * e / muBar P + P.p * delta P * (P.T - s))
  else 0
noncomputable def kfun (P : Params N d) (s e u : ℝ) : ℝ :=
  if 0 < e then wfun P s e * u / e else 0
noncomputable def Psi (P : Params N d) (s : ℝ) (a : Fin N → ℝ) (b : Fin d → ℝ) : ℝ :=
  (1 / 2) * (bco P * wfun P s (∑ i, a i) - rho P * delta P * (P.T - s)) ^ 2 * sigmaSq P b
    + rho P * c1 P a + (1 / 2) * rho P * c2 P b
    + rho P * delta P * (P.T - s) * (∑ i, a i) + rho P * P.h / 2 * sigmaSq P b
    - bco P / 2 * wfun P s (∑ i, a i) ^ 2 * sigmaSq P b
    - 2 * rho P * kfun P s (∑ i, a i) (sigmaSq P b) * c1 P a
noncomputable def cellIdx (T : ℝ) (n : ℕ) (t : ℝ) : ℕ := ⌈t * 2 ^ n / T⌉₊ - 1
noncomputable def stepR (T : ℝ) (n : ℕ) (z : ℕ → ℝ) (t : ℝ) : ℝ := z (cellIdx T n t)
noncomputable def obj (P : Params N d) (s z g : ℝ) : ℝ :=
  c1 P (ahat P z) + delta P * (P.T - s) * (∑ i, ahat P z i)
    + (1 / 2) * (c2 P (bhat P g) + qSB P s z * sigmaSq P (bhat P g))
end DRX
end DemandResponse.SecondBest


