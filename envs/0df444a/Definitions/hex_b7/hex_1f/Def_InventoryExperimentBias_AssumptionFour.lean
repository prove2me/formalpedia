-- Prove2me | Definitions.hex_b7.hex_1f.Def_InventoryExperimentBias_AssumptionFour
-- name    : InventoryExperimentBias_AssumptionFour
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:23:21.048569+00:00
-- url     : https://prove2.me/theorems/b71f0ac6-0820-5db5-91c8-cbedf8980c6a
-- title:
--   Assumption 4 — independence
-- statement:
--   (1) In each period the forecast-error pairs $(\epsilon_{n,t}(0),\epsilon_{n,t}(1))$ are mutually independent across items. (2) The whole assignment process is independent of the joint demand process and the joint forecasting signals, and every $\epsilon_{n,t}(w)$ is independent of $D_{n,t}-\mu_{n,t}$. In design expectations the assignment law is the outer finite mass function.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Assumption 4, p. 12

import Definitions.hex_93.hex_80.Def_InventoryExperimentBias_AssumptionThree

open ProbabilityTheory

namespace InventoryExperimentBias

universe u

/-- Assumption 4. (1) In each period the forecast-error pairs `(ε_{n,t}(0), ε_{n,t}(1))` are
mutually independent across items. (2) The whole assignment process (every finite system's
assignment matrix) is independent of the joint demand process and the joint forecasting
signals; and every `ε_{n,t}(w)` is independent of `D_{n,t}-μ_{n,t}`. In the design expectations the
assignment law is additionally represented by the outer finite mass function. -/
def AssumptionFour {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) : Prop :=
  (∀ t, iIndepFun (fun n omega => (S.error false n t omega, S.error true n t omega)) D.P) ∧
  (∀ w n t, IndepFun (S.error w n t) (D.centeredDemand n t) D.P) ∧
  IndepFun (fun omega => fun N => S.assignment N omega)
    (fun omega => ((fun w n t => S.error w n t omega), (fun n t => D.demand n t omega))) D.P

end InventoryExperimentBias


