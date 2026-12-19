-- Prove2me | Definitions.hex_93.hex_80.Def_InventoryExperimentBias_AssumptionThree
-- name    : InventoryExperimentBias_AssumptionThree
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:21:45.614492+00:00
-- url     : https://prove2.me/theorems/9380e26b-7b53-507c-9fea-5b01d7c1a6de
-- title:
--   Assumption 3 — bounded errors and affine multiplier regime
-- statement:
--   One deterministic radius almost surely bounds every error and uniformly keeps every positive finite system's predictive multiplier nonnegative and strictly below every finite-system item margin.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Assumption 3, p. 12

import Definitions.hex_78.hex_3f.Def_InventoryExperimentBias_ScenarioTwo

open MeasureTheory

namespace InventoryExperimentBias

universe u

/-- Assumption 3: one deterministic error radius uniformly keeps every predictive multiplier in
the affine margin regime. -/
def AssumptionThree {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) : Prop :=
  ∃ eta : ℝ, 0 < eta ∧
    (∀ w n t, ∀ᵐ omega ∂D.P, |S.error w n t omega| ≤ eta) ∧
    ∀ N, 0 < N → ∀ W t, ∀ᵐ omega ∂D.P,
      0 ≤ S.predictiveMultiplier N W t omega ∧
        ∀ n : Fin N, S.predictiveMultiplier N W t omega < (finiteSystem D N).margin n

end InventoryExperimentBias


