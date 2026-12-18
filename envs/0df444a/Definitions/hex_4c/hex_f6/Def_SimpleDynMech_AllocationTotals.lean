-- Prove2me | Definitions.hex_4c.hex_f6.Def_SimpleDynMech_AllocationTotals
-- name    : SimpleDynMech_AllocationTotals
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T22:15:22.015517+00:00
-- url     : https://prove2.me/theorems/4cf6f89a-b61c-5f8b-9543-e11c20d26c88
-- title:
--   Service, revenue and sales by arriving generation
-- statement:
--   For an allocation rule $r$, the expected weight of service for a buyer present in period $t$ is given by
--   $$Q_t(v)=d_t r_t(v)+(1-r_t(v))Q_{t+1}(v),\qquad Q_T=0.$$
--   Discount weights give expected discounted service, and unit weights give the probability of eventual service. Integrating the discounted service weight in value gives the envelope utility. Revenue and units sold are then summed over the original generations using their arrival densities. This expresses both objectives in terms of allocations.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, Lemma 2 p. 13, proof of Theorems 1–2 pp. 16–17, and Section 4, equation (5) and Claims 3–4, pp. 20–21.

import Definitions.hex_30.hex_ef.Def_SimpleDynMech_Revenue

namespace SimpleDynMech
open MeasureTheory Set

/-- Expected service weight conditional on presence in period t. Use the discounts as
weights for surplus, and constant unit weights for expected units sold. -/
noncomputable def serviceWeight (m : Market) (d : ℕ → ℝ) (r : ℕ → ℝ → ℝ) (t : ℕ) (v : ℝ) : ℝ :=
  if h : t < m.T then d t * r t v + (1-r t v) * serviceWeight m d r (t+1) v else 0
termination_by m.T-t

/-- Utility reconstructed by integrating the discounted service weight. -/
noncomputable def allocationUtility (m : Market) (r : ℕ → ℝ → ℝ) (t : ℕ) (v : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..v, serviceWeight m m.δ r t u

/-- Total revenue, summed over arriving generations, as a functional of allocations. -/
noncomputable def allocationRevenue (m : Market) (r : ℕ → ℝ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range m.T, ∫ v in Icc (0:ℝ) 1,
    (v * serviceWeight m m.δ r t v - allocationUtility m r t v) * m.f t v ∂m.μ

/-- Total units sold, summed over arriving generations. -/
noncomputable def allocationSold (m : Market) (r : ℕ → ℝ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range m.T, ∫ v in Icc (0:ℝ) 1,
    serviceWeight m (fun _ => 1) r t v * m.f t v ∂m.μ

end SimpleDynMech


