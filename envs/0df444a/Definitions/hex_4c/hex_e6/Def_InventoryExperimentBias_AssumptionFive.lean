-- Prove2me | Definitions.hex_4c.hex_e6.Def_InventoryExperimentBias_AssumptionFive
-- name    : InventoryExperimentBias_AssumptionFive
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:26:03.755791+00:00
-- url     : https://prove2.me/theorems/4ce6ce39-e8e6-5aa7-ba26-a93302058bc3
-- title:
--   Assumption 5 — uniform moment and parameter bounds
-- statement:
--   Demand locations and ranges and all three economic parameter sequences are uniformly bounded, while item margins have a common strictly positive lower bound.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Assumption 5, p. 13

import Definitions.hex_b7.hex_1f.Def_InventoryExperimentBias_AssumptionFour

namespace InventoryExperimentBias

universe u

/-- Assumption 5: uniform demand/cost bounds and margins bounded away from zero. -/
def AssumptionFive {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    (D : MeanFieldPrimitives T Omega) : Prop :=
  (∃ K : ℝ, ∀ n t, |D.trueMean n t| + |D.range n t| ≤ K) ∧
  (∃ K : ℝ, ∀ n, |D.price n| ≤ K ∧ |D.orderCost n| ≤ K ∧ |D.holdingCost n| ≤ K) ∧
  ∃ m0 : ℝ, 0 < m0 ∧ ∀ n, m0 ≤ D.price n - D.orderCost n

end InventoryExperimentBias


