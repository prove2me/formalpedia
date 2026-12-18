-- Prove2me | Definitions.hex_49.hex_b1.Def_InterviewSched_DeferredAcceptance
-- name    : InterviewSched_DeferredAcceptance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:06.379932+00:00
-- url     : https://prove2.me/theorems/49b1cafd-9dcc-5f12-99aa-6e89a32c2204
-- title:
--   Algorithm 5 — applicant-proposing DA on interim preferences, truncated and interview-only lists
-- statement:
--   Applicant-proposing DA with an initial matching and rejection history: while some unmatched applicant has a listed position that has not rejected her, she proposes to her most preferred such position (interim order, ties to the least index); the position accepts iff it strictly interim prefers her to its current match (rejecting the latter), else rejects her. Lists: full interim preferences; Subroutine 4's truncation before the applicant's most preferred non-interviewed position; or only interviewed positions. `NoRealizedTies` says no interim tie involves a realized value.
--
--   **Formalization Note.** The least-index unmatched applicant proposes first (the paper leaves the order free). The run is computed for $nm+m$ proposals, enough since each proposal adds a new rejection or matches an unmatched position.
-- source:
--   arXiv:2602.20358v2, Algorithm 5, p. 39; Subroutine 4, p. 38; Section 5, p. 18

import Mathlib
import Definitions.hex_c3.hex_4b.Def_InterviewSched_Algorithm1

set_option autoImplicit false

open Classical

namespace InterviewSched

/-! Algorithm 5 (Applicant Proposing DA), arXiv:2602.20358v2, p. 39, on interim preferences, with
an initial matching and a rejection history; its truncated-list use in Subroutine 4 (p. 38) and the
interview-only lists of Section 5 (p. 18). -/

variable {n m : ℕ}

/-- Applicants' preference lists: `(i, j) ∈ L` iff position `p_j` is listed in `≻_{a_i}`. The
order on a list is the interim order `≻^Z_{a_i}` (by `v^Z_{i,·}`), ties to the least index. -/
abbrev PrefLists (n m : ℕ) := Finset (Fin n × Fin m)

/-- `p_j` is ranked above `p_{j'}` in applicant `a_i`'s tie-broken interim order. -/
def RanksAbove (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (i : Fin n)
    (j j' : Fin m) : Prop :=
  vZ I ω Z i j' < vZ I ω Z i j ∨ (vZ I ω Z i j = vZ I ω Z i j' ∧ j < j')

/-- Every position listed: the full interim preferences `≻^Z_{a_i}` (Proposition 17; Algorithm 2
line 14). -/
def fullLists : PrefLists n m := Finset.univ

/-- Subroutine 4, lines 1-5: each applicant's interim order truncated before her most preferred
non-interviewed position; only interviewed positions remain. -/
noncomputable def truncatedLists (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) :
    PrefLists n m :=
  Z.filter fun p => ∀ j', (p.1, j') ∉ Z → RanksAbove I ω Z p.1 p.2 j'

/-- "The applicants' preferences induced only by the values realized by interviews" (Section 5):
each applicant lists exactly the positions she interviewed, ordered by realized value. -/
def interviewedLists (Z : InterviewSet n m) : PrefLists n m := Z

/-- `a_i`'s most preferred listed position that has not rejected her (line 2), ties to the least
index. -/
noncomputable def daTop (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (s : State n m) (i : Fin n) : Option (Fin m) :=
  (List.finRange m).foldl
    (fun best j =>
      if (i, j) ∈ L ∧ (i, j) ∉ s.rej then
        match best with
        | none => some j
        | some b => if vZ I ω s.Z i b < vZ I ω s.Z i j then some j else some b
      else best)
    none

/-- One proposal of Algorithm 5 (lines 1-8) on the interim preferences given `s.Z`: the
least-index unmatched applicant with a listed position that has not rejected her proposes to her
most preferred such position; the position accepts iff it strictly interim prefers her to its
current match (an unmatched position accepts), rejecting its previous match; else it rejects her.
`none` when the loop condition fails. The proposal order (least index first) is a reading: the
paper only requires "∃ a_i". -/
noncomputable def daStep (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (s : State n m) : Option (StepInfo n m × State n m) :=
  match (List.finRange n).find?
      (fun i => decide (s.μ i = none ∧ ∃ j, (i, j) ∈ L ∧ (i, j) ∉ s.rej)) with
  | none => none
  | some i =>
    match daTop I ω L s i with
    | none => none
    | some j =>
      if posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) then
        some (⟨i, j, Act.proposalAccepted⟩,
          { s with
            μ := acceptInto s.μ i j
            rej := match partner s.μ j with
              | none => s.rej
              | some i' => insert (i', j) s.rej })
      else
        some (⟨i, j, Act.proposalRejected⟩, { s with rej := insert (i, j) s.rej })

/-- Step budget of Algorithm 5: every proposal adds a new rejection or matches a previously
unmatched position, so at most `nm + m` proposals. -/
def fuelDA (n m : ℕ) : ℕ := n * m + m

/-- The events and the state after running Algorithm 5 from `s` for at most `fuel` proposals. -/
noncomputable def daLog (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) :
    ℕ → State n m → List (StepInfo n m × State n m) × State n m
  | 0, s => ([], s)
  | f + 1, s =>
    match daStep I ω L s with
    | none => ([], s)
    | some (e, s') =>
      let r := daLog I ω L f s'
      ((e, s') :: r.1, r.2)

/-- Algorithm 5 from state `s` (initial matching `s.µ`, rejection history `s.rej`, interim
preferences given `s.Z`), to termination. -/
noncomputable def daRun (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (s : State n m) : State n m :=
  (daLog I ω L (fuelDA n m) s).2

/-- Applicant-proposing DA from the empty matching and no rejections, on the interim preferences
given `Z` with applicants' lists `L` and positions' full interim preferences `≻^Z_{p_j}`: the
output matching. -/
noncomputable def daFromEmpty (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (L : PrefLists n m) : Matching n m :=
  (daRun I ω L ⟨Matching.empty, Z, ∅⟩).μ

/-- No interim tie involves a realized value: for every interviewed pair `(a_i, p_j) ∈ Z`, the
realized `v_{i,j}` differs from `a_i`'s interim utility for every other position, and the
realized `u_{j,i}` differs from `p_j`'s interim utility for every other applicant (ties between two
prior means are allowed). Under continuous priors this fails only on a null set. It is the premise
added to Proposition 17, Corollary 17.1 and Proposition 18 (ii) (see their differences). -/
def NoRealizedTies (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) : Prop :=
  ∀ i j, (i, j) ∈ Z →
    (∀ j', j' ≠ j → vZ I ω Z i j' ≠ ω.1 i j) ∧ (∀ i', i' ≠ i → uZ I ω Z j i' ≠ ω.2 j i)

end InterviewSched


