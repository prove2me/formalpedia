-- Prove2me | Definitions.hex_dd.hex_1d.Def_OpRiskInspection_RandomVsPeriodic_Normalized
-- name    : OpRiskInspection_RandomVsPeriodic_Normalized
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:59:15.563445+00:00
-- url     : https://prove2.me/theorems/dd1db92d-f905-5bf2-9028-cfe953b2ae9c
-- title:
--   Normalized operating costs of random and periodic inspection
-- statement:
--   Normalized cost functions for comparing the optimal random and periodic inspection contracts of Kim and Xu.
--
--   Measure time in units of $1/r$ and money in units of $c/r$. With frequency $v$ write $\varepsilon=r/v$ for the normalized inspection interval, $\beta=L\lambda/(cr)$ for the normalized loss intensity (Assumption 1 gives $\beta>1$) and $k=Kr/c$ for the normalized inspection cost. Define
--
--   $$\psi(z)=\min_{0<x\le 1}\,(zx-\log x)=\begin{cases} z, & z\le 1,\\ 1+\log z, & z\ge 1,\end{cases}\qquad h(\varepsilon)=\frac{1}{e^{\varepsilon}-1}.$$
--
--   The three operating-cost functions are
--
--   1. random policy: $C_R(\varepsilon)=\psi\!\left(\beta\,\frac{\varepsilon}{1+\varepsilon}\right)$;
--   2. periodic policy without effort: $C_D^0(\varepsilon)=\beta\left(1-\frac{\varepsilon}{e^{\varepsilon}-1}\right)$;
--   3. periodic policy inducing effort throughout the cycle: $C_D^A(\varepsilon)=1-\frac{\varepsilon}{e^{\varepsilon}-1}+\psi\!\left(\frac{\beta(1-e^{-\varepsilon})}{2}\right)$,
--
--   and $C_D=\min(C_D^0,C_D^A)$. Up to the affine change $V=(\bar\mu-c\,[C+k\,h(\varepsilon)])/r$, these are the principal's optimal reduced payoffs at a fixed frequency: $C_R$ comes from the branches $\bar V_R,V_R^0$ of (EC.2), and $C_D$ from the branches $\bar V_D,\underline V_D,V_D^0$ of (EC.4), after the penalty $P$ is optimized.
--
--   **Formalization Note** `psiR`, `hInsp`, `betaN`, `costR`, `cost0D`, `costAD`, `costD` are these functions; they are plain real functions with no measure theory.
-- source:
--   Kim and Xu, Operational Risk Management: Optimal Inspection Policy, SSRN 3491006 (July 2023), §4.2 pp. 14-15 and (EC.2), (EC.4), pp. ec5-ec6

import Mathlib
import Definitions.hex_82.hex_ea.Def_OpRiskInspection_RandomVsPeriodic_Setting

namespace OpRiskInspection.RandomVsPeriodic

/-- The effort-optimized cost `ψ(z) = min_{x ∈ (0,1]} (z x - log x)`:
equal to `z` for `z ≤ 1` and to `1 + log z` for `z ≥ 1`. -/
noncomputable def psiR (z : ℝ) : ℝ := if z ≤ 1 then z else 1 + Real.log z

/-- Normalized discounted inspection count `h(ε) = 1/(e^ε - 1)`, with `ε = r/v`. -/
noncomputable def hInsp (ε : ℝ) : ℝ := 1 / (Real.exp ε - 1)

/-- The normalized loss intensity `β = Lλ/(c r)`; Assumption 1 gives `β > 1`. -/
noncomputable def betaN (p : Params) : ℝ := p.L * p.lam / (p.c * p.r)

/-- Normalized optimal operating cost of the random policy at `ε = r/v`. -/
noncomputable def costR (β ε : ℝ) : ℝ := psiR (β * (ε / (1 + ε)))

/-- Normalized operating cost of the periodic policy without effort. -/
noncomputable def cost0D (β ε : ℝ) : ℝ := β * (1 - ε / (Real.exp ε - 1))

/-- Normalized optimal operating cost of the periodic policy inducing effort through the cycle. -/
noncomputable def costAD (β ε : ℝ) : ℝ :=
  1 - ε / (Real.exp ε - 1) + psiR (β * (1 - Real.exp (-ε)) / 2)

/-- Normalized optimal operating cost of the periodic policy at `ε = r/v`. -/
noncomputable def costD (β ε : ℝ) : ℝ := min (cost0D β ε) (costAD β ε)

end OpRiskInspection.RandomVsPeriodic


