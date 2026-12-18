-- Prove2me | Definitions.hex_cd.hex_9f.Def_InterviewSched_AdaptivePolicy
-- name    : InterviewSched_AdaptivePolicy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:52.63593+00:00
-- url     : https://prove2.me/theorems/cd9f301f-a7bd-525b-985e-b0deb514e356
-- title:
--   Adaptive (possibly randomized) interviewing algorithms — the class of Proposition 11
-- statement:
--   An adaptive interviewing algorithm with seed space $S$ repeatedly either requests a new interview or stops and outputs a matching, as a function of the seed and of the results of the interviews conducted so far (it never sees unrevealed values). Its run on (realization, seed) yields the interview set and the output matching.
--
--   **Formalization Note.** The history is encoded as the interview set together with the realization, with the requirement that decisions depend only on the revealed entries; the order of past requests is recoverable from the seed and these results. Requests are measurable in (realization, seed). A request for an already interviewed pair stops the run.
-- source:
--   arXiv:2602.20358v2, Proposition 11, p. 13; adaptive interviewing, p. 2; proof, p. 47

import Mathlib
import Definitions.hex_95.hex_b5.Def_InterviewSched_InterimStability

set_option autoImplicit false

open Classical

namespace InterviewSched

/-! Adaptive, possibly randomized, interviewing algorithms (the class of Proposition 11,
arXiv:2602.20358v2, p. 13; adaptive interviewing, p. 2; proof, p. 47). -/

variable {n m : ℕ}

/-- Two realizations agree on the results of the interviews in `Z`. -/
def AgreeOn (Z : InterviewSet n m) (ω ω' : ValueTable n m) : Prop :=
  ∀ p ∈ Z, ω.1 p.1 p.2 = ω'.1 p.1 p.2 ∧ ω.2 p.2 p.1 = ω'.2 p.2 p.1

/-- An adaptive interviewing algorithm with random seeds in `S` (the policy may depend on the
instance, which is fixed before it). Given the seed and the interviews conducted so far with
their results, it either requests one more interview (`next = some (i, j)`) or stops
(`next = none`) and outputs a matching (`out`). It sees the realization only through the results
of conducted interviews (`next_adapted`, `out_adapted`); the order of past requests is
determined by the seed and these results, so this is no loss of generality. A parallel algorithm
is the special case whose requests within a batch ignore the batch's results. Measurability in
(seed, realization) makes its failure probability well defined. -/
structure AdaptivePolicy (n m : ℕ) (S : Type*) [MeasurableSpace S] where
  next : S → InterviewSet n m → ValueTable n m → Option (Fin n × Fin m)
  out : S → InterviewSet n m → ValueTable n m → Matching n m
  next_adapted : ∀ s Z ω ω', AgreeOn Z ω ω' → next s Z ω = next s Z ω'
  out_adapted : ∀ s Z ω ω', AgreeOn Z ω ω' → out s Z ω = out s Z ω'
  next_measurable : ∀ Z o, MeasurableSet {p : ValueTable n m × S | next p.2 Z p.1 = o}
  out_measurable : ∀ Z μ, MeasurableSet {p : ValueTable n m × S | out p.2 Z p.1 = μ}

namespace AdaptivePolicy

variable {S : Type*} [MeasurableSpace S]

/-- The interview set after `t` requests (a request of an already interviewed pair, like `none`,
stops the algorithm). -/
def interviewsAt (A : AdaptivePolicy n m S) (s : S) (ω : ValueTable n m) : ℕ → InterviewSet n m
  | 0 => ∅
  | t + 1 =>
    let Z := interviewsAt A s ω t
    match A.next s Z ω with
    | none => Z
    | some p => if p ∈ Z then Z else insert p Z

/-- The final interview set (at most `nm` interviews are possible). -/
def interviews (A : AdaptivePolicy n m S) (s : S) (ω : ValueTable n m) : InterviewSet n m :=
  A.interviewsAt s ω (n * m)

/-- The output matching. -/
def output (A : AdaptivePolicy n m S) (s : S) (ω : ValueTable n m) : Matching n m :=
  A.out s (A.interviews s ω) ω

end AdaptivePolicy

end InterviewSched


