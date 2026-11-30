-- Prove2me | Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium
-- name    : PeskirShiryaev_AmericanPut_Premium
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:54:08.3095+00:00
-- url     : https://prove2.me/theorems/93ab69b2-f26b-4880-ab47-a3ee2fab4151
-- title:
--   The early-exercise-premium functional $U^c$
-- statement:
--   For a function $c:\mathbb R\to\mathbb R$, calendar time $t$ and stock state $x$, define
--
--   $$U^c(t,x)=e^{-r(T-t)}\,E\big[G(X^x_{T-t})\big]+rK\int_0^{T-t}e^{-ru}\,P\big(X^x_u\le c(t+u)\big)\,du,$$
--
--   where $X^x_u=x\exp(\sigma B_u+(r-\sigma^2/2)u)$ is the geometric Brownian stock of the model and $G(y)=(K-y)^+$ is the put payoff.
--
--   This is the function (25.2.40) of the uniqueness proof of Theorem 25.3. With $c=b$ the optimal boundary, the early-exercise-premium representation (25.2.36) states $V=U^b$; the free-boundary equation states $U^c(t,c(t))=G(c(t))$.
--
--   **Formalization Note** Elapsed times are converted to `ℝ≥0` with `toNNReal`; the probability is the real part of the measure of the event.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, eq. (25.2.40), p. 386

import Definitions.hex_28.hex_71.Def_PeskirShiryaev_AmericanPut_Kernels

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

noncomputable def Model.U {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (c : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-M.r * (M.T - t)) *
      (∫ ω, M.payoff (M.stock x (M.T - t).toNNReal ω) ∂M.P) +
    M.r * M.K * (∫ u in (0 : ℝ)..(M.T - t), Real.exp (-M.r * u) *
      (M.P {ω | M.stock x u.toNNReal ω ≤ c (t + u)}).toReal)

end PeskirShiryaev.AmericanPut


