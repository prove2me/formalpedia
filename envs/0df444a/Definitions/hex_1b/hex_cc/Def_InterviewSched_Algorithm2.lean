-- Prove2me | Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2
-- name    : InterviewSched_Algorithm2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:47.277817+00:00
-- url     : https://prove2.me/theorems/1bccb1db-7ddd-5ae7-a4aa-d0f2685e6223
-- title:
--   Algorithm 2 — the Hybrid Adaptive Algorithm with Subroutines 3, 4, 6, its event log, phases and interview rounds
-- statement:
--   Input $m\ge n$; $k=\max\{\lceil10\log_2n\rceil,m-n+1\}$; $A'$ the first $\min\{n,m-(k-1)\}$ applicants. Phase 1: while some applicant of $A'$ is unmatched and not rejected by all, $A''$ is the set of such applicants; Subroutine 3 builds the bipartite graph of pairs $(a_i,p_j)$ with $a_i\in A''$, $p_j$ unmatched, among $a_i$'s interim-most-preferred non-rejecting positions and not yet interviewed, and takes a maximum matching $M$ (chosen by a selector); if $|M|=|A''|$ all pairs of $M$ interview (one round) and DA runs on the truncated lists from the current matching and rejections; otherwise Phase 3 conducts all remaining interviews (Subroutine 6) and returns DA from scratch on the full interim preferences. After Phase 1, Phase 2 runs Algorithm 1 from the current state. The run is recorded as an event log; rounds are Phase-1 conducted iterations, Phase-2 interviews and Subroutine-6 passes with a new interview; $t_0$ is the first Phase-2 event.
--
--   **Formalization Note.** Interviews of one round are logged one at a time in applicant order; the selector is any function of the state returning a maximum matching, and every statement quantifies over all of them.
-- source:
--   arXiv:2602.20358v2, Algorithm 2, p. 15; Subroutine 3, p. 16; Subroutines 4 and 6 and Algorithm 5, pp. 38-39; rounds, p. 43

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness
import Definitions.hex_49.hex_b1.Def_InterviewSched_DeferredAcceptance

set_option autoImplicit false

open Classical

namespace InterviewSched

/-! Algorithm 2 (Hybrid Adaptive Algorithm, p. 15) with Subroutine 3 (Pick Next Interviews, p. 16),
Subroutine 4 (DA on Applicants Truncated Interim Preferences, p. 38), Subroutine 6 (All Interviews
Algorithm, p. 39) and Algorithm 5 (p. 39), arXiv:2602.20358v2. The run is recorded as a log of
events (each interview and each proposal is one event, with the states before and after it), its
phases, and its interview rounds. -/

variable {n m : ℕ}

/-- Line 1: `k = max{⌈10 log₂ n⌉, m − n + 1}` (log base 2, footnote 5). -/
noncomputable def alg2K (n m : ℕ) : ℕ := max ⌈10 * Real.logb 2 n⌉₊ (m - n + 1)

/-- Line 2: `A′ = {a_i | 1 ≤ i ≤ min{n, m − (k − 1)}}` (0-based: `i < min{n, m − (k − 1)}`; the
truncated subtraction gives `A′ = ∅` exactly when the paper's bound is `≤ 0`). -/
noncomputable def alg2Parallel (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < min n (m - (alg2K n m - 1))

/-- Line 6: `A″`, the applicants of `A′` that are unmatched and not rejected by all positions. -/
noncomputable def pendingApplicants (s : State n m) : Finset (Fin n) :=
  (alg2Parallel n m).filter fun i => IsActive s i

/-- Subroutine 3, line 2: `P∗_i`, `a_i`'s interim most preferred positions among those that have
not rejected her. -/
noncomputable def topPositions (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun j =>
    (i, j) ∉ s.rej ∧ ∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j

/-- Subroutine 3, lines 4-5: the edges of `Γ = ((A″, P_free); E)`: `(a_i, p_j)` with `a_i ∈ A″`,
`p_j` unmatched, `p_j ∈ P∗_i` and `(a_i, p_j) ∉ Z`. -/
noncomputable def interviewGraph (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (A'' : Finset (Fin n)) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun p =>
    p.1 ∈ A'' ∧ partner s.μ p.2 = none ∧ p.2 ∈ topPositions I ω s p.1 ∧ p ∉ s.Z

/-- `M` is a matching in the bipartite graph with edge set `E`. -/
def IsGraphMatching (E M : Finset (Fin n × Fin m)) : Prop :=
  M ⊆ E ∧ ∀ p ∈ M, ∀ q ∈ M, (p.1 = q.1 ∨ p.2 = q.2) → p = q

/-- A selector for Subroutine 3, line 6: given the current state and the edge set of `Γ`, the
matching `M` to interview. -/
abbrev Selector (n m : ℕ) := State n m → Finset (Fin n × Fin m) → Finset (Fin n × Fin m)

/-- The selector always returns a maximum(-cardinality) matching of `Γ` ("let M be a maximum
matching in Γ"); every statement about Algorithm 2 quantifies over all such selectors. -/
def IsMaxMatchingSelector (sel : Selector n m) : Prop :=
  ∀ s E, IsGraphMatching E (sel s E) ∧ ∀ M, IsGraphMatching E M → M.card ≤ (sel s E).card

/-- One event of Algorithm 2's run: an interview or a proposal (or, in Phase 2, any iteration of
Algorithm 1), with the states before and after it, its phase (1, 2 or 3) and, for Phase-1
events, the (1-based) iteration of the main while-loop it belongs to (`0` otherwise). -/
structure Entry (n m : ℕ) where
  info : StepInfo n m
  before : State n m
  after : State n m
  phase : ℕ
  iter : ℕ

/-- One iteration of Phase 1 (the main while-loop): its starting state, `A″` and `M`. -/
structure Phase1Iter (n m : ℕ) where
  start : State n m
  pending : Finset (Fin n)
  M : Finset (Fin n × Fin m)

/-- The pairs of `M` in increasing applicant index (the parallel interviews of one round are
logged in this order). -/
def matchingList (M : Finset (Fin n × Fin m)) : List (Fin n × Fin m) :=
  (List.finRange n).filterMap fun i =>
    ((List.finRange m).find? fun j => decide ((i, j) ∈ M)).map fun j => (i, j)

/-- Conduct the interviews `ps` one after another, logging each. -/
def interviewEntries (phase iter : ℕ) : List (Fin n × Fin m) → State n m → List (Entry n m) × State n m
  | [], s => ([], s)
  | p :: ps, s =>
    let s' : State n m := { s with Z := insert p s.Z }
    let r := interviewEntries phase iter ps s'
    (⟨⟨p.1, p.2, Act.interview⟩, s, s', phase, iter⟩ :: r.1, r.2)

/-- Run Algorithm 5 for at most `fuel` proposals, logging each proposal. -/
noncomputable def daEntries (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (phase iter : ℕ) : ℕ → State n m → List (Entry n m) × State n m
  | 0, s => ([], s)
  | f + 1, s =>
    match daStep I ω L s with
    | none => ([], s)
    | some (e, s') =>
      let r := daEntries I ω L phase iter f s'
      (⟨e, s, s', phase, iter⟩ :: r.1, r.2)

/-- Result of Phase 1: its events, its loop iterations, the state at its end, and whether it
ended in the fallback (line 12, `|M| ≠ |A″|`). -/
structure Phase1Result (n m : ℕ) where
  log : List (Entry n m)
  iters : List (Phase1Iter n m)
  final : State n m
  fellBack : Bool

/-- Phase 1, lines 5-19: while some applicant of `A′` is unmatched and not rejected by all, pick
`M` (Subroutine 3); if `|M| = |A″|`, conduct its interviews in parallel (one round) and run
Subroutine 4 (Algorithm 5 from the current `µ` and rejections on the truncated interim lists);
else fall back. Each conducted iteration adds an interview, so `nm + 1` iterations suffice. -/
noncomputable def phase1Loop (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) :
    ℕ → ℕ → State n m → Phase1Result n m
  | 0, _, s => ⟨[], [], s, false⟩
  | f + 1, t, s =>
    let A'' := pendingApplicants s
    if A''.card = 0 then ⟨[], [], s, false⟩
    else
      let M := sel s (interviewGraph I ω s A'')
      if M.card = A''.card then
        let r1 := interviewEntries 1 t (matchingList M) s
        let r2 := daEntries I ω (truncatedLists I ω r1.2.Z) 1 t (fuelDA n m) r1.2
        let r := phase1Loop I ω sel f (t + 1) r2.2
        ⟨r1.1 ++ r2.1 ++ r.log, ⟨s, A'', M⟩ :: r.iters, r.final, r.fellBack⟩
      else ⟨[], [⟨s, A'', M⟩], s, true⟩

/-- Subroutine 6, one pass `ℓ`: every `a_i` (1-based `i`) interviews `p_{1 + ((i + ℓ − 1) mod m)}`
if they have not met (0-based: position `(i + ℓ) mod m`). -/
def allInterviewsPass (ℓ : ℕ) (s : State n m) : List (Fin n × Fin m) :=
  (List.finRange n).filterMap fun i =>
    ((List.finRange m).find? fun j => decide (j.val = (i.val + ℓ) % m)).bind fun j =>
      if (i, j) ∈ s.Z then none else some (i, j)

/-- Subroutine 6, passes `ℓ ∈ ls`: the events, the final state, and the number of passes with at
least one new interview (each such pass is one interview round). -/
def allInterviews : List ℕ → State n m → List (Entry n m) × State n m × ℕ
  | [], s => ([], s, 0)
  | ℓ :: ls, s =>
    let ps := allInterviewsPass ℓ s
    let r1 := interviewEntries 3 0 ps s
    let r := allInterviews ls r1.2
    (r1.1 ++ r.1, r.2.1, (if ps = [] then 0 else 1) + r.2.2)

/-- A complete run of Algorithm 2. `phase1Rounds`, `phase2Rounds`, `phase3Rounds` count interview
rounds: one per Phase-1 loop iteration that conducts its interviews, one per Phase-2 iteration
that conducts an interview (PDF 43: "each interview in Phase 2 is interpreted as a single parallel
interview round"), one per Subroutine-6 pass with at least one new interview. -/
structure Alg2Run (n m : ℕ) where
  log : List (Entry n m)
  phase1 : Phase1Result n m
  final : State n m
  phase1Rounds : ℕ
  phase2Rounds : ℕ
  phase3Rounds : ℕ

/-- Phase 2 (line 20): Algorithm 1 from the Phase-1 state `(µ, Z, Rej)`; each iteration is one
event. -/
noncomputable def phase2Entries (I : Instance n m) (ω : ValueTable n m) (s : State n m) :
    List (Entry n m) :=
  (List.range (numIters I ω s)).filterMap fun t =>
    (step I ω (stateAt I ω s t)).map fun r => ⟨r.1, stateAt I ω s t, r.2, 2, 0⟩

/-- Algorithm 2 on realization `ω` with selector `sel` (input condition `m ≥ n`). Phase 3
(lines 13-14): Subroutine 6 from the current `Z`, then Algorithm 5 from the empty matching and no
rejections on the full interim preferences. -/
noncomputable def alg2 (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) :
    Alg2Run n m :=
  let p1 := phase1Loop I ω sel (n * m + 1) 1 State.empty
  let r1Rounds := p1.iters.length - (if p1.fellBack then 1 else 0)
  if p1.fellBack then
    let p3 := allInterviews (List.range m) p1.final
    let start : State n m := ⟨Matching.empty, p3.2.1.Z, ∅⟩
    let d := daEntries I ω fullLists 3 0 (fuelDA n m) start
    ⟨p1.log ++ p3.1 ++ d.1, p1, d.2, r1Rounds, 0, p3.2.2⟩
  else
    let l2 := phase2Entries I ω p1.final
    ⟨p1.log ++ l2, p1, finalState I ω p1.final, r1Rounds,
      (l2.filter fun e => decide (e.info.act = Act.interview)).length, 0⟩

namespace Alg2Run

/-- Total number of interview rounds. -/
def rounds (r : Alg2Run n m) : ℕ := r.phase1Rounds + r.phase2Rounds + r.phase3Rounds

/-- Algorithm 2 reached Phase 3 (the fallback of line 13). -/
def ReachedPhase3 (r : Alg2Run n m) : Prop := r.phase1.fellBack = true

/-- Number of Phase-1 loop iterations. -/
def phase1Iterations (r : Alg2Run n m) : ℕ := r.phase1.iters.length

/-- The trace: the state after the first `t` events (`t = 0`: the empty start; past the last
event: the final state). -/
def trace (r : Alg2Run n m) (t : ℕ) : State n m :=
  if t = 0 then State.empty else
    match r.log[t - 1]? with
    | some e => e.after
    | none => r.final

/-- The transition point of Algorithm 2: the first event of Phase 2 (1-based index into the
log; Section 4.2: Phase 2 "corresponds to running … Algorithm 1 starting at the transition point
t0"); `none` if Phase 2 is never reached. -/
def t0 (r : Alg2Run n m) : Option ℕ :=
  if r.phase1.fellBack then none else some (r.phase1.log.length + 1)

/-- The `t`-th event (1-based). -/
def entry (r : Alg2Run n m) (t : ℕ) : Option (Entry n m) :=
  if t = 0 then none else r.log[t - 1]?

end Alg2Run

/-- k-eventual-happiness for applicants of Algorithm 2's run. -/
def Alg2HappyApplicants (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) (k : ℕ) :
    Prop :=
  EventualHappyApplicants I ω (alg2 I ω sel).trace k

/-- `ω` is a k-bad realization for Algorithm 2 (Definition 3.6 on Algorithm 2's run, `t₀` = the
first Phase-2 event). -/
def Alg2KBad (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) (k : ℕ) : Prop :=
  IsKBad I ω (alg2 I ω sel).trace (alg2 I ω sel).t0 k

/-- Algorithm 2 terminated: Phase 1 ended by its loop condition or by the fallback (not by the
step budget); if Phase 2 was entered, the Phase-2 run of Algorithm 1 stopped; if Phase 3 was
entered, its final DA stopped. -/
def Alg2Run.Terminated (I : Instance n m) (ω : ValueTable n m) (r : Alg2Run n m) : Prop :=
  (r.phase1.fellBack = true ∨ pendingApplicants r.phase1.final = ∅) ∧
    (r.phase1.fellBack = false → Terminates I ω r.phase1.final) ∧
    (r.phase1.fellBack = true → daStep I ω fullLists r.final = none)

/-- Number of interviews conducted in Phase 1 of the run. -/
def Alg2Run.phase1Interviews (r : Alg2Run n m) : ℕ :=
  (r.log.filter fun e => decide (e.phase = 1 ∧ e.info.act = Act.interview)).length

/-- Number of interviews conducted in Phase 2 of the run. -/
def Alg2Run.phase2Interviews (r : Alg2Run n m) : ℕ :=
  (r.log.filter fun e => decide (e.phase = 2 ∧ e.info.act = Act.interview)).length

end InterviewSched


