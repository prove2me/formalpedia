-- Prove2me | Definitions.hex_28.hex_e9.Def_AIWorkflow_LongRunData
-- name    : AIWorkflow_LongRunData
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:51:51.828068+00:00
-- url     : https://prove2.me/theorems/28e925b8-a712-554a-b10c-fecf8d4da143
-- title:
--   Job design, long-run cost (8), and the real-RAM cost model
-- statement:
--   Long-run data add manual and AI-verification skills and step-indexed hand-off times to a workflow; the final step's hand-off time is zero. A job design partitions the ordered task sequence into nonempty consecutive jobs. Each job's wage bill is total job skill times total task time plus its hand-off time; the final job has no hand-off. `IsLongRunMinimum` is the attained joint minimum over every AI strategy and job design. `CostsBounded` says every skill and time cost, and every nonzero hand-off time, lies in $[1/B,B]$. The module also fixes the machine model for Propositions 3 and 4: a uniform real RAM (one finite instruction list for all inputs) with real memory cells, rational constants, $+,-,\times,/$, natural logarithm, floor, indirect load/store at a floored address, a conditional jump on $\le$, and halt. Each executed instruction costs one unit and the running time is the number of machine steps until halting, so a program cannot report its own cost. The input layouts put $m$ (and for Problem (8) also $B,\varepsilon$) and the step data in fixed cells; the output codes record each step's mode (manual 0, automated 1, augmented 2) and each job's last step. `complexityLog x = max(1, log x)` and `accuracyFactor ε = max(1, 1/ε)` are the usual floors of asymptotic factors.
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, Definition 6, Equations (7)-(8), pp. 22-25, and Appendix B.4-B.5, OA-17-OA-21 (PDF 62-66)

import Mathlib
import Definitions.hex_a2.hex_8f.Def_AIWorkflow_Workflow

namespace AIWorkflow

/-- Long-run skill and hand-off data layered on a short-run workflow. -/
structure LongRunData {m : ℕ} (W : Workflow m) where
  manualSkill : Fin m → ℝ
  verifySkill : Fin m → ℝ
  handoffTime : Fin m → ℝ
  manualSkill_nonneg : ∀ i, 0 ≤ manualSkill i
  verifySkill_nonneg : ∀ i, 0 ≤ verifySkill i
  handoffTime_nonneg : ∀ i, 0 ≤ handoffTime i
  final_handoff : handoffTime W.last = 0

/-- Skill inherited by a manual task or by the augmented endpoint of an AI chain. -/
noncomputable def taskSkill {m : ℕ} {W : Workflow m} (L : LongRunData W)
    (t : Task m) : ℝ :=
  if t.ai then L.verifySkill t.finish else L.manualSkill t.start

/-- A job design partitions the already ordered task list into nonempty consecutive jobs. -/
def IsJobDesign {m : ℕ} (tasks : List (Task m)) (jobs : List (List (Task m))) : Prop :=
  jobs ≠ [] ∧ (∀ j ∈ jobs, j ≠ []) ∧ jobs.flatten = tasks

noncomputable def jobSkill {m : ℕ} {W : Workflow m} (L : LongRunData W)
    (job : List (Task m)) : ℝ :=
  (job.map (taskSkill L)).sum

noncomputable def jobTaskTime {m : ℕ} (W : Workflow m) (job : List (Task m)) : ℝ :=
  (job.map (taskTime W)).sum

/-- The hand-off is attached to the final step in a nonfinal job.  The `none` branch is outside
`IsJobDesign` and merely makes the definition total. -/
noncomputable def jobHandoff {m : ℕ} {W : Workflow m} (L : LongRunData W)
    (job : List (Task m)) : ℝ :=
  match job.getLast? with
  | none => 0
  | some t => L.handoffTime t.finish

noncomputable def finalJobCost {m : ℕ} (W : Workflow m) (L : LongRunData W)
    (job : List (Task m)) : ℝ :=
  jobSkill L job * jobTaskTime W job

noncomputable def nonfinalJobCost {m : ℕ} (W : Workflow m) (L : LongRunData W)
    (job : List (Task m)) : ℝ :=
  jobSkill L job * (jobHandoff L job + jobTaskTime W job)

/-- Equation (8), with zero hand-off for the final job. -/
noncomputable def longRunCost {m : ℕ} (W : Workflow m) (L : LongRunData W) :
    List (List (Task m)) → ℝ
  | [] => 0
  | [job] => finalJobCost W L job
  | job :: next :: rest => nonfinalJobCost W L job + longRunCost W L (next :: rest)

/-- The attained minimum of Equation (8), jointly over every feasible AI strategy and job design. -/
def IsLongRunMinimum {m : ℕ} (W : Workflow m) (L : LongRunData W) (OPT : ℝ) : Prop :=
  (∃ tasks jobs, IsStrategy W tasks ∧ IsJobDesign tasks jobs ∧ longRunCost W L jobs = OPT) ∧
  ∀ tasks jobs, IsStrategy W tasks → IsJobDesign tasks jobs → OPT ≤ longRunCost W L jobs

/-! ### Machine model for Propositions 3 and 4

The source counts unit-cost arithmetic operations of a dynamic program on real inputs, with
table look-ups at computed indices and (in Appendix B.5) rounding to powers of `1 + ε'`.  We fix
one uniform real RAM: a single finite instruction list, run on every input size, whose memory
cells hold reals.  Every executed instruction costs one unit.  The program cannot report its own
cost: the running time is the number of machine steps until it halts. -/

/-- Real-RAM instructions.  Cell `a` is read as `mem a`; `load`/`store` address the cell
`⌊mem a⌋` (negative addresses read cell `0`).  Division by zero and the logarithm of a nonpositive
number return Lean's total-function values. -/
inductive RAMInstr
  | const (d : ℕ) (q : ℚ)
  | add (d a b : ℕ)
  | sub (d a b : ℕ)
  | mul (d a b : ℕ)
  | div (d a b : ℕ)
  | log (d a : ℕ)
  | floor (d a : ℕ)
  | load (d a : ℕ)
  | store (a s : ℕ)
  | jumpLe (a b target : ℕ)
  | halt

/-- Machine state: program counter and real memory. -/
structure RAMState where
  pc : ℕ
  mem : ℕ → ℝ

/-- The machine has halted when the program counter is on `halt` or past the program. -/
def RAMHalted (P : List RAMInstr) (s : RAMState) : Prop :=
  P[s.pc]? = none ∨ P[s.pc]? = some RAMInstr.halt

/-- One machine step; a halted state is a fixed point. -/
noncomputable def ramStep (P : List RAMInstr) (s : RAMState) : RAMState :=
  let w := fun (d : ℕ) (x : ℝ) => Function.update s.mem d x
  let addr := fun (a : ℕ) => (⌊s.mem a⌋).toNat
  match P[s.pc]? with
  | none => s
  | some RAMInstr.halt => s
  | some (RAMInstr.const d q) => ⟨s.pc + 1, w d (q : ℝ)⟩
  | some (RAMInstr.add d a b) => ⟨s.pc + 1, w d (s.mem a + s.mem b)⟩
  | some (RAMInstr.sub d a b) => ⟨s.pc + 1, w d (s.mem a - s.mem b)⟩
  | some (RAMInstr.mul d a b) => ⟨s.pc + 1, w d (s.mem a * s.mem b)⟩
  | some (RAMInstr.div d a b) => ⟨s.pc + 1, w d (s.mem a / s.mem b)⟩
  | some (RAMInstr.log d a) => ⟨s.pc + 1, w d (Real.log (s.mem a))⟩
  | some (RAMInstr.floor d a) => ⟨s.pc + 1, w d ((⌊s.mem a⌋ : ℤ) : ℝ)⟩
  | some (RAMInstr.load d a) => ⟨s.pc + 1, w d (s.mem (addr a))⟩
  | some (RAMInstr.store a src) => ⟨s.pc + 1, Function.update s.mem (addr a) (s.mem src)⟩
  | some (RAMInstr.jumpLe a b t) => if s.mem a ≤ s.mem b then ⟨t, s.mem⟩ else ⟨s.pc + 1, s.mem⟩

/-- The state after `n` steps from memory `mem` with the program counter at `0`. -/
noncomputable def ramRun (P : List RAMInstr) (mem : ℕ → ℝ) (n : ℕ) : RAMState :=
  (ramStep P)^[n] ⟨0, mem⟩

/-- `P` started on memory `mem` halts within `T` steps, and its final memory satisfies `post`. -/
def RAMHaltsWithin (P : List RAMInstr) (mem : ℕ → ℝ) (T : ℝ) (post : (ℕ → ℝ) → Prop) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ T ∧ RAMHalted P (ramRun P mem n) ∧ post (ramRun P mem n).mem

/-- Input layout for Problem (1): cell `0` holds `m`; cells `1+i`, `1+m+i`, `1+2m+i` hold
`t_i^M`, `t_i^A`, `q_i` (zero-based step `i`); every other cell holds `0`. -/
noncomputable def shortRunInput {m : ℕ} (W : Workflow m) (k : ℕ) : ℝ :=
  if k = 0 then (m : ℝ)
  else if h : k - 1 < m then W.manualTime ⟨k - 1, h⟩
  else if h : k - 1 - m < m then W.verifyTime ⟨k - 1 - m, h⟩
  else if h : k - 1 - 2 * m < m then W.success ⟨k - 1 - 2 * m, h⟩
  else 0

/-- Input layout for Problem (8): cells `0,1,2` hold `m, B, ε`; cells `3 + j*m + i`, `j = 0..5`,
hold `t_i^M, t_i^A, q_i, c_i^M, c_i^A, t_i^H`; every other cell holds `0`. -/
noncomputable def longRunInput {m : ℕ} (W : Workflow m) (L : LongRunData W) (B ε : ℝ)
    (k : ℕ) : ℝ :=
  if k = 0 then (m : ℝ) else if k = 1 then B else if k = 2 then ε
  else if h : k - 3 < m then W.manualTime ⟨k - 3, h⟩
  else if h : k - 3 - m < m then W.verifyTime ⟨k - 3 - m, h⟩
  else if h : k - 3 - 2 * m < m then W.success ⟨k - 3 - 2 * m, h⟩
  else if h : k - 3 - 3 * m < m then L.manualSkill ⟨k - 3 - 3 * m, h⟩
  else if h : k - 3 - 4 * m < m then L.verifySkill ⟨k - 3 - 4 * m, h⟩
  else if h : k - 3 - 5 * m < m then L.handoffTime ⟨k - 3 - 5 * m, h⟩
  else 0

/-- Output code of a strategy: cell `1+i` holds `0` if step `i` is manual, `1` if it is
automated (a non-final step of an AI chain) and `2` if it is augmented (the end of an AI chain).
This code determines the strategy. -/
def EncodesStrategy {m : ℕ} (tasks : List (Task m)) (mem : ℕ → ℝ) : Prop :=
  ∀ t ∈ tasks, ∀ i : Fin m, t.start ≤ i → i ≤ t.finish →
    mem (i.val + 1) = (if t.ai = false then 0 else if i = t.finish then 2 else 1)

open Classical in
/-- Output code of a job design: cell `m+1+i` holds `1` if step `i` is the last step of a job and
`0` otherwise. -/
noncomputable def EncodesJobs {m : ℕ} (jobs : List (List (Task m))) (mem : ℕ → ℝ) : Prop :=
  ∀ job ∈ jobs, ∀ t ∈ job, ∀ i : Fin m, t.start ≤ i → i ≤ t.finish →
    mem (m + 1 + i.val) = (if job.getLast? = some t ∧ i = t.finish then 1 else 0)

/-- The standard algorithmic convention that logarithmic factors are at least one.  This is
the additive-constant convention used in Appendix B.5 when `mB` is close to `1`. -/
noncomputable def complexityLog (x : ℝ) : ℝ := max 1 (Real.log x)

/-- The standard approximation-scheme convention that the accuracy factor is at least one
(`ε⁻¹` for `ε ≤ 1`, constant for coarser accuracy). -/
noncomputable def accuracyFactor (ε : ℝ) : ℝ := max 1 ε⁻¹

/-- All skill and time costs, and every nonzero hand-off cost, lie in `[1/B,B]`. -/
def CostsBounded {m : ℕ} (W : Workflow m) (L : LongRunData W) (B : ℝ) : Prop :=
  (∀ i, 1 / B ≤ W.manualTime i ∧ W.manualTime i ≤ B) ∧
  (∀ i, 1 / B ≤ W.verifyTime i ∧ W.verifyTime i ≤ B) ∧
  (∀ i, 1 / B ≤ L.manualSkill i ∧ L.manualSkill i ≤ B) ∧
  (∀ i, 1 / B ≤ L.verifySkill i ∧ L.verifySkill i ≤ B) ∧
  (∀ i, L.handoffTime i = 0 ∨ (1 / B ≤ L.handoffTime i ∧ L.handoffTime i ≤ B))

end AIWorkflow


