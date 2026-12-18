-- Prove2me | Definitions.hex_c3.hex_4b.Def_InterviewSched_Algorithm1
-- name    : InterviewSched_Algorithm1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:34.52179+00:00
-- url     : https://prove2.me/theorems/c34b0fd4-089a-5192-8446-fab2dae5133d
-- title:
--   Algorithm 1 — the Sequential Adaptive Algorithm as a step function on (µ, Z, Rej), its run and trace
-- statement:
--   The state is $(\mu,Z,\mathrm{Rej})$. An iteration selects the least-index applicant $a_{i^*}$ that is unmatched and not rejected by all positions; among the positions that have not rejected her it takes those she interim prefers most, then the one whose current match has the smallest interim value (unmatched first), then the least index. If the pair has not interviewed and the position interim prefers $a_{i^*}$ to its match, they interview. Otherwise, if the position weakly prefers its match, it rejects $a_{i^*}$ (without an interview if they never met); else it rejects its match and is tentatively matched to $a_{i^*}$. The run from a start state gives the trace $s_0,s_1,\dots$ (iteration $t$ maps $s_{t-1}$ to $s_t$), the event of each iteration, the number of iterations $T$ and the final state.
--
--   **Formalization Note.** The run is computed for $2nm+m$ iterations, which suffices because every iteration adds a new interview or rejection or matches a previously unmatched position; Lemma 3 states that the run has stopped by then. Iterations are 1-based as in the paper.
-- source:
--   arXiv:2602.20358v2, Algorithm 1, p. 8 (footnote 11); analysis conventions, pp. 22-25

import Mathlib
import Definitions.hex_95.hex_b5.Def_InterviewSched_InterimStability

set_option autoImplicit false

open Classical

namespace InterviewSched

/-! Algorithm 1 (Sequential Adaptive Algorithm), arXiv:2602.20358v2, p. 8, as a step function on
the state `(µ, Z, Rej)`, with its run, trace `s_0, s_1, …, s_T` and event labels. -/

variable {n m : ℕ}

/-- State of Algorithms 1, 2 and 5: the tentative matching `µ`, the interview set `Z` and the
rejections so far `Rej` (a pair `(i, j) ∈ Rej` means `p_j` has rejected `a_i`; Algorithm 1
needs it for "has not been rejected", and Algorithm 2 passes it on, Remark p. 14). -/
structure State (n m : ℕ) where
  μ : Matching n m
  Z : InterviewSet n m
  rej : Finset (Fin n × Fin m)

/-- The default start: empty matching, no interviews, no rejections. -/
def State.empty : State n m := ⟨Matching.empty, ∅, ∅⟩

/-- The four possible outcomes of an iteration of Algorithm 1 (lines 5-14), also used for the
proposals of Algorithm 5: an interview (lines 6-7), a rejection without an interview (line 10
with `(a_{i∗}, p_{j∗}) ∉ Z`), a proposal that is rejected (line 10 with `(a_{i∗}, p_{j∗}) ∈ Z`),
and an accepted proposal (lines 12-13). -/
inductive Act
  | interview
  | rejectNoInterview
  | proposalRejected
  | proposalAccepted
  deriving DecidableEq

/-- What an iteration did: the selected applicant `a_{i∗}`, position `p_{j∗}` and outcome. -/
structure StepInfo (n m : ℕ) where
  app : Fin n
  pos : Fin m
  act : Act

/-- `IsProposal` : the iteration is a proposal (lines 8-14 with `(a_{i∗}, p_{j∗}) ∈ Z`). -/
def StepInfo.IsProposal (e : StepInfo n m) : Prop :=
  e.act = Act.proposalRejected ∨ e.act = Act.proposalAccepted

/-- Applicant `a_i` is unmatched and has not been rejected by all positions (line 2). -/
def IsActive (s : State n m) (i : Fin n) : Prop :=
  s.μ i = none ∧ ∃ j, (i, j) ∉ s.rej

/-- Line 3: the smallest index of an unmatched applicant not rejected by all positions. -/
noncomputable def selectApplicant (s : State n m) : Option (Fin n) :=
  (List.finRange n).find? (fun i => decide (IsActive s i))

/-- Line 4 with footnote 11: among the positions that have not rejected `a_i`, those she interim
prefers most (`P∗`); among them the one giving the smallest interim value to its current match
(unmatched = `⊥` is minimal); remaining ties to the least index. -/
noncomputable def pickPosition (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (i : Fin n) : Option (Fin m) :=
  (List.finRange m).foldl
    (fun best j =>
      if (i, j) ∈ s.rej then best
      else
        match best with
        | none => some j
        | some b =>
          if vZ I ω s.Z i b < vZ I ω s.Z i j ∨
              (vZ I ω s.Z i j = vZ I ω s.Z i b ∧
                posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ b)
          then some j else some b)
    none

/-- `µ` after `p_j` accepts `a_i`: `a_i ↦ p_j`, and `p_j`'s previous match becomes unmatched. -/
def acceptInto (μ : Matching n m) (i : Fin n) (j : Fin m) : Matching n m :=
  fun i' => if i' = i then some j else if μ i' = some j then none else μ i'

/-- One iteration of Algorithm 1 (lines 2-17). Returns `none` when the loop condition fails
(the algorithm stops and returns `µ`), otherwise the iteration's event and the new state:
* line 5: if `(a_{i∗}, p_{j∗}) ∉ Z` and `a_{i∗} ≻^Z_{p_{j∗}} µ(p_{j∗})`, interview
  (`Z := Z ∪ {(i∗, j∗)}`);
* line 9-10: otherwise, if `µ(p_{j∗}) ⪰^Z_{p_{j∗}} a_{i∗}`, `p_{j∗}` rejects `a_{i∗}` (an
  un-interviewed pair lands here: rejection without interview);
* lines 12-13: otherwise `p_{j∗}` rejects its current match (added to `Rej`) and is
  tentatively matched to `a_{i∗}`. -/
noncomputable def step (I : Instance n m) (ω : ValueTable n m) (s : State n m) :
    Option (StepInfo n m × State n m) :=
  match selectApplicant s with
  | none => none
  | some i =>
    match pickPosition I ω s i with
    | none => none
    | some j =>
      if (i, j) ∉ s.Z ∧ posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) then
        some (⟨i, j, Act.interview⟩, { s with Z := insert (i, j) s.Z })
      else if ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ j then
        some (⟨i, j, if (i, j) ∈ s.Z then Act.proposalRejected else Act.rejectNoInterview⟩,
          { s with rej := insert (i, j) s.rej })
      else
        some (⟨i, j, Act.proposalAccepted⟩,
          { s with
            μ := acceptInto s.μ i j
            rej := match partner s.μ j with
              | none => s.rej
              | some i' => insert (i', j) s.rej })

/-- `stateAt I ω s₀ t` is the state `s_t` after `t` iterations of Algorithm 1 started from
`s₀` (it stays constant once the algorithm has stopped). Iteration `t ≥ 1` transforms
`s_{t-1}` into `s_t`; `Z_t` of line 16 is `(stateAt I ω s₀ t).Z`. -/
noncomputable def stateAt (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) : ℕ → State n m
  | 0 => s₀
  | t + 1 =>
    match step I ω (stateAt I ω s₀ t) with
    | none => stateAt I ω s₀ t
    | some (_, s') => s'

/-- The event of iteration `t` (1-based): `none` if `t = 0` or the algorithm stopped before
iteration `t`. -/
noncomputable def iterInfo (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (t : ℕ) :
    Option (StepInfo n m) :=
  if t = 0 then none else (step I ω (stateAt I ω s₀ (t - 1))).map Prod.fst

/-- A step budget: every iteration adds a new interview, or a new rejection, or matches a
previously unmatched position (positions never become unmatched in Algorithm 1), so a run
from a reachable state has at most `2nm + m` iterations. -/
def fuel1 (n m : ℕ) : ℕ := 2 * n * m + m

/-- The run from `s₀` has stopped after `fuel1 n m` iterations (Lemma 3 asserts this). -/
def Terminates (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) : Prop :=
  step I ω (stateAt I ω s₀ (fuel1 n m)) = none

/-- `T`, the number of iterations of the run from `s₀`: the first `t` at which the loop
condition fails (the budget `fuel1 n m + 1` if it never fails within the budget). -/
noncomputable def numIters (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) : ℕ :=
  ((List.range (fuel1 n m + 1)).find?
      (fun t => (step I ω (stateAt I ω s₀ t)).isNone)).getD (fuel1 n m + 1)

/-- The state at termination (the output matching is its `µ`, the final interview set its
`Z`). -/
noncomputable def finalState (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) :
    State n m :=
  stateAt I ω s₀ (fuel1 n m)

/-- Algorithm 1 from the empty start (`µ = ∅`, `Z = ∅`, no rejections). -/
noncomputable def alg1 (I : Instance n m) (ω : ValueTable n m) : State n m :=
  finalState I ω State.empty

/-- The trace `t ↦ s_t` of Algorithm 1 from the empty start. -/
noncomputable def alg1Trace (I : Instance n m) (ω : ValueTable n m) : ℕ → State n m :=
  stateAt I ω State.empty

/-- The event of iteration `t` of Algorithm 1 from the empty start. -/
noncomputable def alg1Info (I : Instance n m) (ω : ValueTable n m) (t : ℕ) :
    Option (StepInfo n m) :=
  iterInfo I ω State.empty t

/-- `T` for Algorithm 1 from the empty start. -/
noncomputable def alg1T (I : Instance n m) (ω : ValueTable n m) : ℕ :=
  numIters I ω State.empty

end InterviewSched


