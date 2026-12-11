-- Prove2me | Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds
-- name    : AdaptiveRefresh_Main_RAMExecutionBounds
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T21:10:07.056271+00:00
-- url     : https://prove2.me/theorems/6c02e7a6-b6cc-59ec-b1bf-2319b72a0d42
-- title:
--   Resource constants and the RAM execution matching predicate
-- statement:
--   The constants specify the size, initialization, and update budgets. The matching predicate requires termination, budget compliance at every output, and a completed reference state with the same live and sampled edges up to permutation.

import Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh

namespace AdaptiveRefresh.Main.RAMImplementation

/-- A matching witness names the reference boundary for every emitted snapshot. -/
def SampledExecutionMatches (K n m T : ℕ) (η : ℝ) (G : Graph) (S S' : Strategy)
    (B : ResourceBounds) (ram ref : ℕ → ℝ) : Prop :=
  ∃ k first rest,
    let state := interaction (sampledRefreshProgram K) n m 0 T η G true S ram k
    state.done = true ∧ state.outputs = first :: rest ∧
    (first.work : ℝ) ≤ initBudget B n m η ∧
    ∀ j o, state.outputs[j]? = some o →
      ReweightedSubgraph n o.G o.H ∧
      (o.H.length : ℝ) ≤ sizeBudget B n m η ∧
      (o.work : ℝ) - first.work ≤ updateBudget B m j η ∧
      ∃ i, let r := budgetRefreshRun K m n G η T false S' ref i
           Completed η (initialMaxDegree n G) false r ∧ r.live.Perm o.G ∧ r.H.Perm o.H

/-- Resource constants shared by the exact and sampled branches. -/
noncomputable def sampledTransferBounds (K : ℕ) (c : ℝ) : ResourceBounds where
  sizeConstant := (10^4 : ℝ) * (4*K)
  initConstant := 10^12 * ((K : ℝ) + ⌈c⌉₊ + 10)
  updateConstant := 10^12 * ((K : ℝ) + ⌈c⌉₊ + 10)
  sizeLogExponent := 2
  sizeAccuracyExponent := 2
  initLogExponent := 6
  initAccuracyExponent := 4
  updateLogExponent := 6
  updateAccuracyExponent := 4

end AdaptiveRefresh.Main.RAMImplementation


