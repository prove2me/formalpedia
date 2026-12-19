-- Prove2me | Definitions.hex_57.hex_04.Def_InventoryExperimentBias_AssumptionOne
-- name    : InventoryExperimentBias_AssumptionOne
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:11:34.352331+00:00
-- url     : https://prove2.me/theorems/57040999-1227-5b5e-bbaf-2ae1c9bb8428
-- title:
--   Assumption 1 — nonnegative support and no inventory overshoot
-- statement:
--   Every estimated lower support is nonnegative, and each affine target minus the next-period affine target is at most the current true-demand lower support.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Assumption 1, p. 9

import Definitions.hex_66.hex_c0.Def_InventoryExperimentBias_ScenarioOne

namespace InventoryExperimentBias

universe u

/-- Assumption 1: nonnegative estimated supports and no adjacent-period overshoot of affine targets. -/
def AssumptionOne {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (D : UniformDemandPolicyData R) : Prop :=
  (∀ W n t, 0 ≤ D.forecastMean W n t - D.range n t) ∧
  ∀ W n (t : Fin T) (hnext : t.val + 1 < T),
    affineTarget D W n t - affineTarget D W n ⟨t.val + 1, hnext⟩ ≤
      D.trueMean n t - D.range n t

end InventoryExperimentBias


