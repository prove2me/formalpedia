-- Prove2me | Definitions.hex_ec.hex_15.Def_InventoryExperimentBias_AssumptionSix
-- name    : InventoryExperimentBias_AssumptionSix
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:37.795223+00:00
-- url     : https://prove2.me/theorems/ec159940-6c3e-5c72-9c64-27f0f7451e36
-- title:
--   Assumption 6 — parameter limits
-- statement:
--   Normalized capacity and the four printed empirical parameter averages converge, period by period, to the five finite constants $\beta_0,\mu_0,\alpha_0,u_0,v_0$.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Assumption 6, p. 13

import Definitions.hex_4c.hex_e6.Def_InventoryExperimentBias_AssumptionFive

open Filter Topology
open scoped BigOperators

namespace InventoryExperimentBias

universe u

/-- Assumption 6's five finite constants and normalized empirical limits. -/
structure AssumptionSix {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) where
  beta0 : ℝ
  mu0 : ℝ
  alpha0 : ℝ
  u0 : ℝ
  v0 : ℝ
  capacity_limit : Tendsto (fun N => D.capacity N / (N : ℝ)) atTop (𝓝 beta0)
  mean_limit : ∀ t, Tendsto
    (fun N => (∑ n : Fin N, D.trueMean n.val t) / (N : ℝ)) atTop (𝓝 mu0)
  range_limit : ∀ t, Tendsto
    (fun N => (∑ n : Fin N, D.range n.val t) / (N : ℝ)) atTop (𝓝 alpha0)
  range_u_limit : ∀ t, Tendsto
    (fun N => (∑ n : Fin N, D.range n.val t *
      (finiteSystem D N).criticalRatio n) / (N : ℝ)) atTop (𝓝 (alpha0 * u0))
  range_v_limit : ∀ t, Tendsto
    (fun N => (∑ n : Fin N, D.range n.val t *
      (finiteSystem D N).inverseTotalMargin n) / (N : ℝ)) atTop (𝓝 (alpha0 * v0))

end InventoryExperimentBias


