-- Prove2me | Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness
-- name    : InterviewSched_Happiness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:02.262064+00:00
-- url     : https://prove2.me/theorems/f6813f50-0576-5b73-ae72-dfa380e07ed7
-- title:
--   Definitions 3.2-3.6 — k-eventual-(mutual-)happiness, transition point t₀, d-positions unhappy, k-bad realizations
-- statement:
--   For a run with trace $t\mapsto s_t$: k-eventual-happiness for applicants holds if every applicant with $k$ interviews interim likes some position among her first $k$ interviews; k-eventual-mutual-happiness requires, for every applicant and every position with $k$ interviews, a partner among its first $k$ interviews with whom they interim like each other. The transition point $t^k_0$ of Algorithm 1 is the first iteration at whose beginning exactly $k-1$ positions are unmatched (undefined if none). The run is d-positions unhappy if $t_0$ exists and at its beginning at least $d$ positions do not interim like their match (unmatched included); it is k-bad if mutual happiness or $k^3$-positions-unhappy fails. Also: the counts of interviews before and from $t_0$, and $Q(t)$ of Lemma 27.
--
--   **Formalization Note.** "The first $k$ interviews" is read temporally (the proofs of Lemmas 24 and 30): the condition is checked in the state where the agent has exactly $k$ interviews; each step adds at most one interview per agent. A run without $t_0$ is k-bad.
-- source:
--   arXiv:2602.20358v2, Definitions 3.2-3.6, pp. 11-12

import Mathlib
import Definitions.hex_c3.hex_4b.Def_InterviewSched_Algorithm1

set_option autoImplicit false

open Classical

namespace InterviewSched

/-! k-eventual-happiness for applicants, the transition point `t^k_0`, k-eventual-mutual-happiness,
d-positions unhappy and k-bad realizations (Definitions 3.2-3.6, arXiv:2602.20358v2, pp. 11-12),
stated for a run given by its trace `tr : ℕ → State n m` (`tr t` = the state after `t` steps;
Algorithm 1's iterations, or Algorithm 2's events). In both algorithms each step adds at most one
interview of each agent, so "the first `k` interviews" of an agent are the interviews she has in
the first state `tr t` in which she has exactly `k` (temporal reading: Lemma 24's proof, "within
her first k interviews"; Lemma 30's proof, "among the first k columns"). -/

variable {n m : ℕ}

/-- Definition 3.2: k-eventual-happiness for applicants: every applicant who has participated in
`k` interviews interim likes at least one of the positions of her first `k` interviews. -/
def EventualHappyApplicants (I : Instance n m) (ω : ValueTable n m) (tr : ℕ → State n m)
    (k : ℕ) : Prop :=
  ∀ t i, appCount (tr t).Z i = k → ∃ j, LikesApp I ω (tr t).Z i j

/-- Definition 3.4: k-eventual-mutual-happiness: every applicant with `k` interviews and some
position of her first `k` interviews interim like each other, and every position with `k`
interviews and some applicant of its first `k` interviews interim like each other. -/
def EventualMutualHappy (I : Instance n m) (ω : ValueTable n m) (tr : ℕ → State n m)
    (k : ℕ) : Prop :=
  (∀ t i, appCount (tr t).Z i = k → ∃ j, LikeEachOther I ω (tr t).Z i j) ∧
    (∀ t j, posCount (tr t).Z j = k → ∃ i, LikeEachOther I ω (tr t).Z i j)

/-- Definition 3.5: d-positions unhappy: the transition point `t₀` exists and at (the beginning
of) iteration `t₀`, i.e. in the state `tr (t₀ - 1)`, at least `d` positions do not interim like
their match (unmatched positions included). -/
def PositionsUnhappy (I : Instance n m) (ω : ValueTable n m) (tr : ℕ → State n m)
    (t₀ : Option ℕ) (d : ℕ) : Prop :=
  ∃ t, t₀ = some t ∧
    d ≤ (Finset.univ.filter fun j : Fin m =>
      ¬ ∃ i, partner (tr (t - 1)).μ j = some i ∧ LikesPos I ω (tr (t - 1)).Z j i).card

/-- Definition 3.6: a k-bad realization: k-eventual-mutual-happiness fails or d-positions
unhappy fails for `d = k³` (in particular a run whose transition point does not exist is
k-bad). -/
def IsKBad (I : Instance n m) (ω : ValueTable n m) (tr : ℕ → State n m) (t₀ : Option ℕ)
    (k : ℕ) : Prop :=
  ¬ (EventualMutualHappy I ω tr k ∧ PositionsUnhappy I ω tr t₀ (k ^ 3))

/-- `⌈10 log₂ n⌉`, the parameter `k` of Lemmas 9, 30, 31, 33, 35-39 (log base 2, footnote 5). -/
noncomputable def kLog (n : ℕ) : ℕ := ⌈10 * Real.logb 2 n⌉₊

/-- Iteration `t` is before the transition point (`t < t₀`; every iteration if `t₀` is
undefined). -/
def BeforeT0 (t₀ : Option ℕ) (t : ℕ) : Prop := ∀ t', t₀ = some t' → t < t'

/-- Iteration `t` is at or after the transition point (`t ≥ t₀`, `t₀` defined). -/
def FromT0 (t₀ : Option ℕ) (t : ℕ) : Prop := ∃ t', t₀ = some t' ∧ t' ≤ t

/-! ### Algorithm 1 -/

/-- Definition 3.3: the transition point `t^k_0` of the run of Algorithm 1 from `s₀`: the first
iteration `t ∈ {1, …, T + 1}` at whose beginning (state `s_{t-1}`) exactly `k - 1` positions are
unmatched (`t = T + 1` is the terminal state); `none` if there is no such iteration (e.g. when
`k > m` or `m > n + k - 1`). Used with `k ≥ 1`. -/
noncomputable def transition (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (k : ℕ) :
    Option ℕ :=
  ((List.range (numIters I ω s₀ + 1)).find?
      (fun t => decide (unmatchedPositions (stateAt I ω s₀ t).μ = k - 1))).map (· + 1)

/-- `t^k_0` for Algorithm 1 from the empty start. -/
noncomputable def alg1T0 (I : Instance n m) (ω : ValueTable n m) (k : ℕ) : Option ℕ :=
  transition I ω State.empty k

/-- k-eventual-happiness for applicants of Algorithm 1's run (the event `D` of Section 3.3). -/
def Alg1HappyApplicants (I : Instance n m) (ω : ValueTable n m) (k : ℕ) : Prop :=
  EventualHappyApplicants I ω (alg1Trace I ω) k

/-- k-eventual-mutual-happiness of Algorithm 1's run. -/
def Alg1MutualHappy (I : Instance n m) (ω : ValueTable n m) (k : ℕ) : Prop :=
  EventualMutualHappy I ω (alg1Trace I ω) k

/-- d-positions unhappy for Algorithm 1's run (at `t^k_0`). -/
def Alg1PositionsUnhappy (I : Instance n m) (ω : ValueTable n m) (k d : ℕ) : Prop :=
  PositionsUnhappy I ω (alg1Trace I ω) (alg1T0 I ω k) d

/-- `ω` is a k-bad realization for Algorithm 1. -/
def Alg1KBad (I : Instance n m) (ω : ValueTable n m) (k : ℕ) : Prop :=
  IsKBad I ω (alg1Trace I ω) (alg1T0 I ω k) k

/-- Iteration `t` of Algorithm 1 (from the empty start) is an interview of `(a_i, p_j)`. -/
def Alg1InterviewAt (I : Instance n m) (ω : ValueTable n m) (t : ℕ) (i : Fin n) (j : Fin m) :
    Prop :=
  alg1Info I ω t = some ⟨i, j, Act.interview⟩

/-- The number of interviews conducted in iterations `t < t^k_0` ("up to iteration `t₀`"; all
interviews of the run if `t₀` is undefined). -/
noncomputable def alg1InterviewsBeforeT0 (I : Instance n m) (ω : ValueTable n m) (k : ℕ) : ℕ :=
  ((Finset.range (fuel1 n m + 2)).filter fun t =>
    BeforeT0 (alg1T0 I ω k) t ∧ ∃ i j, Alg1InterviewAt I ω t i j).card

/-- The number of interviews conducted in iterations `t ≥ t^k_0` (iteration `t₀` included; `0`
if `t₀` is undefined). -/
noncomputable def alg1InterviewsFromT0 (I : Instance n m) (ω : ValueTable n m) (k : ℕ) : ℕ :=
  ((Finset.range (fuel1 n m + 2)).filter fun t =>
    FromT0 (alg1T0 I ω k) t ∧ ∃ i j, Alg1InterviewAt I ω t i j).card

/-- `Q(t)` of Lemma 27: the number of iterations `s` with `t₀ ≤ s ≤ t` that are interviews after
which the two agents interim like each other. -/
noncomputable def alg1Q (I : Instance n m) (ω : ValueTable n m) (k t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter fun s =>
    FromT0 (alg1T0 I ω k) s ∧
      ∃ i j, Alg1InterviewAt I ω s i j ∧ LikeEachOther I ω (alg1Trace I ω s).Z i j).card

end InterviewSched


