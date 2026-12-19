-- Prove2me | Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo
-- name    : InventoryExperimentBias_AssumptionTwo
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:18:11.999774+00:00
-- url     : https://prove2.me/theorems/fcd8a15b-0993-5734-a28d-d03ce94b8f90
-- title:
--   Assumption 2 — margin-bounded true multiplier
-- statement:
--   In every period, the true-demand KKT multiplier $\lambda^*_t$ is strictly smaller than every item margin $m_n$. Here $\lambda^*_t$ is the KKT multiplier of the uniform system whose forecast mean is the true mean, i.e. the Scenario 1 common-error multiplier at $\Delta=0$.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Assumption 2, p. 10

import Definitions.hex_57.hex_04.Def_InventoryExperimentBias_AssumptionOne

namespace InventoryExperimentBias

universe u

/-- Assumption 2 (MB): the true-demand KKT multiplier `λ*_t`, the KKT multiplier of the
uniform system whose forecast mean is the true mean (`Δ = 0`), is strictly below every item
margin in every period. -/
def AssumptionTwo {N T : ℕ} {M : System N T} {Omega : Type u}
    [MeasurableSpace Omega] {R : InventoryRun M Omega} (S : ScenarioOneData R) : Prop :=
  ∀ t n, S.trueMultiplier t < M.margin n

end InventoryExperimentBias


