-- Prove2me | Definitions.hex_96.hex_10.Def_InventoryExperimentBias_AssumptionSeven
-- name    : InventoryExperimentBias_AssumptionSeven
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T18:07:09.734199+00:00
-- url     : https://prove2.me/theorems/96101608-dad4-500a-8171-1e47d5d74bf4
-- title:
--   Assumption 7 — mean-field affine-response limits
-- statement:
--   The infimum item margin $m_*$ is positive, and for every $\lambda\in[0,m_*)$ the normalized empirical affine-response average converges to a finite $k_t(\lambda)$ in each period.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Assumption 7, p. 13

import Definitions.hex_ec.hex_15.Def_InventoryExperimentBias_AssumptionSix

open Filter Topology
open scoped BigOperators

namespace InventoryExperimentBias

universe u

/-- `m_* = inf_n m_n`. -/
noncomputable def mStar {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) : ℝ := sInf (Set.range fun n => D.price n - D.orderCost n)

/-- The normalized finite-system affine-response average. -/
noncomputable def responseAverage {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) (N : ℕ) (t : Fin T) (lambda : ℝ) : ℝ :=
  (∑ n : Fin N, D.range n.val t *
    (2 * ((finiteSystem D N).criticalRatio n -
      (finiteSystem D N).inverseTotalMargin n * lambda) - 1)) / (N : ℝ)

/-- Assumption 7: positive infimum margin and pointwise finite response limits on `[0,m_*)`. -/
structure AssumptionSeven {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) where
  mStar_pos : 0 < mStar D
  k : Fin T → ℝ → ℝ
  response_limit : ∀ t lambda, 0 ≤ lambda → lambda < mStar D →
    Tendsto (fun N => responseAverage D N t lambda) atTop (𝓝 (k t lambda))

end InventoryExperimentBias


