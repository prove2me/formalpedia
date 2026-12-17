-- Prove2me | Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
-- name    : ExpSchoolChoice_Mechanisms
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:57.497753+00:00
-- url     : https://prove2.me/theorems/2e0f892e-a6ed-5b57-8fe0-7ff8c414c7de
-- title:
--   Deferred Acceptance, simplified all-consent EADA, and profitable manipulation
-- statement:
--   1. **Deferred Acceptance** (p. 10) on a sub-problem (remaining students `studs`, remaining schools `schs`, preferences restricted to `schs`). Each student applies to her most preferred school of `schs` that has not yet rejected her. In each round every school $s$ considers the students currently applying to it (those it holds plus the new applicants, i.e. every applicant it has seen and not rejected), keeps the $q_s$ of highest priority and rejects the rest; rejected students apply to their next school in the next round. DA stops at the first round with no rejection (at most $|I|\cdot|S|$ rounds reject someone, which bounds the run) and the tentative assignments become final. The run also records the schools that ever rejected an applicant. `da q P pri` is DA on the whole problem; a student with no school left would be `none`.
--   2. **Simplified EADA** (pp. 11–12, Tang–Yu, all students consent): run DA on the current sub-problem; the **underdemanded** schools are those that never rejected an applicant in this run; each is matched permanently with the students it holds; those schools and students are removed; repeat until no student remains (at most $|S|+1$ iterations are run; each productive one removes a school).
--   3. **Profitable manipulation** of a deterministic mechanism $f$ at the true profile $P$ (Section 4.1, footnote 10): some student $i$ has a report $r$ such that, with everyone else truthful, $f(r,P_{-i})$ assigns $i$ a school she truly prefers to $f(P)(i)$.
--   4. **Profitable manipulation of RM** (dominance reading): some student $i$ has a report $r$ such that her school in every rank-minimizing matching of $(r,P_{-i})$ is, by her true preference, weakly better than her school in every rank-minimizing matching of $P$, and strictly better for some pair.
--
--   **Formalization Note** DA's state is the set of (student, school) rejections and the set of schools that have rejected someone; a held student re-applies each round to the school holding her, which is the paper's cumulative tentative holding. DA is the procedure, not "the student-optimal stable matching".
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Section 3.1, pp. 10–12; Section 4.1, p. 14; footnote 10, p. 26

import Mathlib
import Definitions.hex_db.hex_7f.Def_SchoolChoice_TTC_Model
import Definitions.hex_05.hex_59.Def_ExpSchoolChoice_Model

namespace ExpSchoolChoice

/-!
# Deferred Acceptance, simplified EADA, and profitable manipulation

Freer, Klein and Ortega, *Experimental School Choice with Parents*, arXiv:2603.24615v1,
Section 3.1, pp. 10–12 (PDF 11–13): student-proposing DA, the simplified all-consent EADA
(Tang–Yu implementation), and Section 4.1, p. 14 (PDF 15) / footnote 10, p. 26 (PDF 27):
profitable manipulation.

**Formalization Note.**
* DA runs on a sub-problem: a set `studs` of remaining students and a set `schs` of remaining
  schools, with the same capacities and every preference restricted to `schs` (the induced
  order). The whole problem is `studs = schs = univ`.
* State of DA: the set `rej` of pairs `(i, s)` such that school `s` has rejected student `i` so
  far, and
  the set `everRej` of schools that have rejected at least one applicant so far. A student's
  current application is her most preferred school of `schs` that has not rejected her
  (`none` if every school of `schs` has rejected her).
* One round: every school `s` considers the students whose current application is `s` — the
  students it holds tentatively plus the new applicants, which together are all applicants it
  has seen and not yet rejected, and a rejected student never applies to `s` again — keeps the
  `q_s` of them with highest priority and rejects the others (a student is rejected iff at least
  `q_s` other applicants to `s` have higher priority). Rejected students move on to their next
  school in the next round. This is the round of p. 10 ("holds up to `q_s` applicants with
  highest priority among those who have applied so far").
* Termination: a round without rejection leaves the state unchanged, and each other round adds
  at least one new (student, school) rejection, so after `|I|·|S| + 1` rounds DA has stopped;
  the outcome is every student's current application, i.e. the tentative assignment.
* Simplified EADA (pp. 11–12): run DA on the current sub-problem; the underdemanded schools are
  the remaining schools that never rejected an applicant in this run; each of them is matched
  permanently with the students it holds; those schools and students are removed; repeat until
  no student remains. Every productive iteration removes at least one school, so `|S| + 1`
  iterations suffice; a student still unassigned when the fuel runs out gets `none`. All
  students consent (p. 12), so no priority is ever reinstated.
-/

open SchoolChoice.TTC

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- State of a DA run: the (student, school) rejections so far, and the schools that have rejected
some applicant. -/
structure DAState (I S : Type) where
  /-- `(i, s) ∈ rej`: school `s` has rejected student `i` so far. -/
  rej : Finset (I × S)
  /-- The schools that have rejected at least one applicant so far. -/
  everRej : Finset S

/-- The initial DA state: nobody has been rejected. -/
def DAState.init : DAState I S := ⟨∅, ∅⟩

/-- Student `i`'s current application: her most preferred school in `schs` that has not
rejected her (`none` if there is none). -/
def application (P : I → Pref S) (schs : Finset S) (rej : Finset (I × S)) (i : I) : Option S :=
  ((List.finRange (Fintype.card S)).map (P i).symm).find?
    (fun s => decide (s ∈ schs ∧ (i, s) ∉ rej))

/-- The students of `studs` currently applying to school `s`. -/
def applicants (P : I → Pref S) (studs : Finset I) (schs : Finset S) (rej : Finset (I × S))
    (s : S) : Finset I :=
  studs.filter (fun i => application P schs rej i = some s)

/-- The applicants rejected by `s` in this round: those with at least `q s` other applicants to
`s` of higher priority. -/
def rejectedBy (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) (studs : Finset I)
    (schs : Finset S) (rej : Finset (I × S)) (s : S) : Finset I :=
  let A := applicants P studs schs rej s
  A.filter (fun i => q s ≤ (A.filter (fun j => pri s j < pri s i)).card)

/-- One DA round on the sub-problem `(studs, schs)`. -/
def daStep (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) (studs : Finset I)
    (schs : Finset S) (st : DAState I S) : DAState I S where
  rej := st.rej ∪ schs.biUnion (fun s => (rejectedBy q P pri studs schs st.rej s).image (·, s))
  everRej := st.everRej ∪ schs.filter (fun s => (rejectedBy q P pri studs schs st.rej s).Nonempty)

/-- Run DA rounds from state `st` with at most `fuel` rounds: stop at the first round in which
no student is rejected (the state is then returned unchanged). -/
def daLoop (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) (studs : Finset I)
    (schs : Finset S) : ℕ → DAState I S → DAState I S
  | 0, st => st
  | fuel + 1, st =>
    let st' := daStep q P pri studs schs st
    if st'.rej = st.rej then st else daLoop q P pri studs schs fuel st'

/-- The final DA state on the sub-problem `(studs, schs)`: rounds are run until a round rejects
nobody, with fuel `|I|·|S| + 1`, which always suffices (each round that rejects someone adds a
new student–school rejection, and there are at most `|I|·|S|` of them). -/
def daFinal (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) (studs : Finset I)
    (schs : Finset S) : DAState I S :=
  daLoop q P pri studs schs (Fintype.card I * Fintype.card S + 1) DAState.init

/-- The DA outcome on the sub-problem `(studs, schs)`: each student's tentative (final)
assignment; students outside `studs` are reported as `none`. -/
def daOutcome (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) (studs : Finset I)
    (schs : Finset S) : I → Option S :=
  fun i => if i ∈ studs then application P schs (daFinal q P pri studs schs).rej i else none

/-- Student-proposing Deferred Acceptance on the whole problem (p. 10). -/
def da (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) : I → Option S :=
  daOutcome q P pri Finset.univ Finset.univ

/-- The EADA iteration with `fuel` remaining iterations, remaining students `studs`, remaining
schools `schs` and permanent assignments `acc` made so far. -/
def eadaAux (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) :
    ℕ → Finset I → Finset S → (I → Option S) → I → Option S
  | 0, _, _, acc => acc
  | fuel + 1, studs, schs, acc =>
    if studs = ∅ then acc else
      let st := daFinal q P pri studs schs
      let under := schs.filter (fun s => s ∉ st.everRej)
      let fixed := studs.filter (fun i => ∃ s ∈ under, application P schs st.rej i = some s)
      eadaAux q P pri fuel (studs \ fixed) (schs \ under)
        (fun i => if i ∈ fixed then application P schs st.rej i else acc i)

/-- Simplified, all-consent Efficiency-Adjusted Deferred Acceptance (pp. 11–12). -/
def eada (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) : I → Option S :=
  eadaAux q P pri (Fintype.card S + 1) Finset.univ Finset.univ (fun _ => none)

/-- A deterministic mechanism `f` (a matching rule, `none` = unassigned) is profitably
manipulable at the true profile `P` (Section 4.1, footnote 10): some student `i` has a report
`r` such that, with everyone else reporting truthfully, `f` assigns her a school she truly
prefers to her assignment under truthful reports. -/
def ProfitablyManipulable (f : (I → Pref S) → I → Option S) (P : I → Pref S) : Prop :=
  ∃ i : I, ∃ r : Pref S, ∃ s s' : S,
    f (Function.update P i r) i = some s ∧ f P i = some s' ∧ P i s < P i s'

/-- RM is profitably manipulable at the true profile `P` (dominance reading, Section 4.1): some
student `i` has a report `r` such that her school in every rank-minimizing matching of
`(r, P_{-i})` is, by her true preference, weakly better than her school in every
rank-minimizing matching of `P`, and strictly better for some pair. So whichever minimizers RM's
random selection picks, the report never hurts `i`, and it helps her for some selection. -/
def RMProfitablyManipulable (q : S → ℕ) (P : I → Pref S) : Prop :=
  ∃ i : I, ∃ r : Pref S,
    (∀ μ ∈ rmSet q (Function.update P i r), ∀ ν ∈ rmSet q P, P i (μ i) ≤ P i (ν i)) ∧
    ∃ μ ∈ rmSet q (Function.update P i r), ∃ ν ∈ rmSet q P, P i (μ i) < P i (ν i)

end ExpSchoolChoice


