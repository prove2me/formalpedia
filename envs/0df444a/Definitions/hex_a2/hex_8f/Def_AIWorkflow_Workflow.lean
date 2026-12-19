-- Prove2me | Definitions.hex_a2.hex_8f.Def_AIWorkflow_Workflow
-- name    : AIWorkflow_Workflow
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:28:58.288253+00:00
-- url     : https://prove2.me/theorems/a28fbfb7-7748-51a9-8fc8-f28e800ae44e
-- title:
--   Finite workflow, AI chains, deployment strategies, and short-run cost
-- statement:
--   A workflow is a nonempty finite ordered sequence of steps. Each step has a nonnegative manual time, a positive AI verification time, and a success probability in $(0,1]$. A task is either one manual step or a contiguous AI chain whose final step is augmented and whose preceding steps are automated. A deployment strategy partitions the whole workflow into such tasks. A chain's success probability is the product of its step probabilities and its expected human time is the endpoint verification time divided by that product. Problem (1) is the sum of task times; `IsShortRunMinimum` says that OPT is an attained minimum over every feasible strategy. The same module defines the exact isolated three-step costs and the proof's manual tie convention for Proposition 1.
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, Definitions 1-5 and Problem (1), pp. 9-14 (PDF 9-14)

import Mathlib

namespace AIWorkflow

/-- A finite nonempty workflow with the short-run cost data of Sections 3--4.
The `success` field is the probability `qᵢ` of one successful AI attempt. -/
structure Workflow (m : ℕ) where
  nonempty : 0 < m
  manualTime : Fin m → ℝ
  verifyTime : Fin m → ℝ
  success : Fin m → ℝ
  manualTime_nonneg : ∀ i, 0 ≤ manualTime i
  verifyTime_pos : ∀ i, 0 < verifyTime i
  success_pos : ∀ i, 0 < success i
  success_le_one : ∀ i, success i ≤ 1

/-- The first step of a nonempty workflow. -/
def Workflow.first {m : ℕ} (W : Workflow m) : Fin m := ⟨0, W.nonempty⟩

/-- The last step of a nonempty workflow. -/
def Workflow.last {m : ℕ} (W : Workflow m) : Fin m :=
  ⟨m - 1, Nat.sub_lt W.nonempty (by decide)⟩

/-- A task is either a manual singleton (`ai = false`) or a nonempty interval forming an
AI chain (`ai = true`).  In an AI chain all steps except `finish` are automated and `finish`
is augmented. -/
structure Task (m : ℕ) where
  start : Fin m
  finish : Fin m
  start_le_finish : start ≤ finish
  ai : Bool
  manual_singleton : ai = false → start = finish

/-- Successive tasks meet without a gap or overlap. -/
inductive ConsecutiveTasks {m : ℕ} : List (Task m) → Prop
  | single (t : Task m) : ConsecutiveTasks [t]
  | cons (t u : Task m) (rest : List (Task m))
      (adjacent : t.finish.val + 1 = u.start.val)
      (tail : ConsecutiveTasks (u :: rest)) : ConsecutiveTasks (t :: u :: rest)

/-- A strategy is the source's ordered partition into manual singleton tasks and AI chains. -/
def IsStrategy {m : ℕ} (W : Workflow m) (tasks : List (Task m)) : Prop :=
  ConsecutiveTasks tasks ∧
    tasks.head?.map Task.start = some W.first ∧
    tasks.getLast?.map Task.finish = some W.last

/-- The product of step-success probabilities over a nonempty interval. -/
noncomputable def chainSuccess {m : ℕ} (W : Workflow m) (t : Task m) : ℝ :=
  ∏ i ∈ Finset.Icc t.start t.finish, W.success i

/-- Expected human time of a task: manual time for a manual singleton, and endpoint
verification time divided by the whole chain's independent success probability for an AI chain. -/
noncomputable def taskTime {m : ℕ} (W : Workflow m) (t : Task m) : ℝ :=
  if t.ai then W.verifyTime t.finish / chainSuccess W t else W.manualTime t.start

/-- Problem (1): total expected human time of a feasible AI strategy. -/
noncomputable def shortRunCost {m : ℕ} (W : Workflow m) (tasks : List (Task m)) : ℝ :=
  (tasks.map (taskTime W)).sum

/-- `OPT` is the attained minimum over every feasible AI strategy, not an infimum with a
default value on an empty set. -/
def IsShortRunMinimum {m : ℕ} (W : Workflow m) (OPT : ℝ) : Prop :=
  (∃ tasks, IsStrategy W tasks ∧ shortRunCost W tasks = OPT) ∧
    ∀ tasks, IsStrategy W tasks → OPT ≤ shortRunCost W tasks

/-- A step is AI-executed when it lies in an AI-chain task (automated internally or augmented
at the endpoint). -/
def AIExecutesStep {m : ℕ} (tasks : List (Task m)) (i : Fin m) : Prop :=
  ∃ t ∈ tasks, t.ai = true ∧ t.start ≤ i ∧ i ≤ t.finish

/-- One step's `(manual time, verification time, success probability)` parameters. -/
abbrev StepParameters := Fin 3 → ℝ

def stepManual (p : StepParameters) : ℝ := p 0
def stepVerify (p : StepParameters) : ℝ := p 1
def stepSuccess (p : StepParameters) : ℝ := p 2

/-- Local parameters in the source model's domain: nonnegative manual time (zero is admitted
by the model, e.g. Example B.2), positive verification time, success probability in `(0,1]`. -/
def ValidStepParameters (p : StepParameters) : Prop :=
  0 ≤ stepManual p ∧ 0 < stepVerify p ∧ 0 < stepSuccess p ∧ stepSuccess p ≤ 1

/-- The two neighbors of the middle step in Proposition 1. -/
abbrev NeighborParameters := Fin 2 → StepParameters

/-- The open, interior parameter domain used for the open-set conclusion of Proposition 1. -/
def InteriorNeighborParameters (n : NeighborParameters) : Prop :=
  ∀ j, 0 < stepManual (n j) ∧ 0 < stepVerify (n j) ∧
    0 < stepSuccess (n j) ∧ stepSuccess (n j) < 1

def localParameters (n : NeighborParameters) (middle : StepParameters) : Fin 3 → StepParameters
  | 0 => n 0
  | 1 => middle
  | 2 => n 1

/-- Cheapest standalone execution, manual or augmented. -/
noncomputable def standaloneCost (p : StepParameters) : ℝ :=
  min (stepManual p) (stepVerify p / stepSuccess p)

noncomputable def localV0 (p : Fin 3 → StepParameters) : ℝ :=
  standaloneCost (p 0) + stepManual (p 1) + standaloneCost (p 2)

/-- The middle step augmented on its own.  Under Proposition 1's starting comparative-advantage
hypothesis this is dominated by `localV0`, but it becomes relevant after `qₖ` rises. -/
noncomputable def localVAI0 (p : Fin 3 → StepParameters) : ℝ :=
  standaloneCost (p 0) + stepVerify (p 1) / stepSuccess (p 1) + standaloneCost (p 2)

noncomputable def localV1 (p : Fin 3 → StepParameters) : ℝ :=
  standaloneCost (p 0) + stepVerify (p 2) / (stepSuccess (p 1) * stepSuccess (p 2))

noncomputable def localV2 (p : Fin 3 → StepParameters) : ℝ :=
  stepVerify (p 2) /
    (stepSuccess (p 0) * stepSuccess (p 1) * stepSuccess (p 2))

noncomputable def localV3 (p : Fin 3 → StepParameters) : ℝ :=
  stepVerify (p 1) / (stepSuccess (p 0) * stepSuccess (p 1)) + standaloneCost (p 2)

/-- Under the paper's tie convention, AI executes the middle step exactly when one of the
three arrangements containing it in an AI chain is strictly cheaper than leaving it manual. -/
noncomputable def LocalAIExecutesMiddle (p : Fin 3 → StepParameters) : Prop :=
  min (localVAI0 p) (min (min (localV1 p) (localV2 p)) (localV3 p)) < localV0 p

end AIWorkflow


