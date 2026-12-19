-- Prove2me | Definitions.hex_9f.hex_bf.Def_AIWorkflow_fragmentationIndex
-- name    : AIWorkflow_fragmentationIndex
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:32.810182+00:00
-- url     : https://prove2.me/theorems/9fbf3604-d2d4-5faa-b225-b9a198e15fbd
-- title:
--   Realized fragmentation and fragmentation index (3)
-- statement:
--   For each independent success/failure pattern, a failed step is charged the lesser of its manual cost and $1/q_i$, while every maximal connected run of successful steps is charged the lesser of one and the run's total manual cost. Realized fragmentation is the sum of these charges. The fragmentation index is its exact expectation, written as a finite sum over all Boolean failure patterns with product Bernoulli weights.
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, fragmentation index (3), p. 18 (PDF 18)

import Mathlib
import Definitions.hex_a2.hex_8f.Def_AIWorkflow_Workflow

namespace AIWorkflow

/-- An exact characterization of a maximal connected successful component: `C` is a nonempty
interval, all of its steps succeed, and every adjacent step outside it fails. -/
def IsMaximalSuccessInterval {m : ℕ} (failed : Fin m → Bool) (C : Finset (Fin m)) : Prop :=
  C.Nonempty ∧
  (∀ i j k, i ∈ C → k ∈ C → i ≤ j → j ≤ k → j ∈ C) ∧
  (∀ i, i ∈ C → failed i = false) ∧
  (∀ i, i ∈ C → ∀ j, j.val + 1 = i.val → j ∈ C ∨ failed j = true) ∧
  (∀ i, i ∈ C → ∀ j, i.val + 1 = j.val → j ∈ C ∨ failed j = true)

/-- Realized fragmentation in display (3).  Components are enumerated from the finite powerset;
the predicate selects exactly the maximal connected runs of nonfailed steps. -/
noncomputable def realizedFragmentation {m : ℕ} (W : Workflow m)
    (failed : Fin m → Bool) : ℝ :=
  by
    classical
    exact (∑ i, if failed i then min (W.manualTime i) (1 / W.success i) else 0) +
      ∑ C ∈ Finset.univ.powerset.filter (IsMaximalSuccessInterval failed),
        min 1 (∑ i ∈ C, W.manualTime i)

/-- Product probability of one independent failure pattern. -/
noncomputable def failurePatternWeight {m : ℕ} (W : Workflow m)
    (failed : Fin m → Bool) : ℝ :=
  ∏ i, if failed i then 1 - W.success i else W.success i

/-- The fragmentation index: the exact finite expectation of display (3) under independent
step failures. -/
noncomputable def fragmentationIndex {m : ℕ} (W : Workflow m) : ℝ :=
  by
    classical
    exact ∑ failed : Fin m → Bool,
      failurePatternWeight W failed * realizedFragmentation W failed

end AIWorkflow


