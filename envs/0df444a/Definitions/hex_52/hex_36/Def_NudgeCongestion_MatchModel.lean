-- Prove2me | Definitions.hex_52.hex_36.Def_NudgeCongestion_MatchModel
-- name    : NudgeCongestion_MatchModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:46.942498+00:00
-- url     : https://prove2.me/theorems/5236d78b-e932-5883-b661-4ce4dbae2fd2
-- title:
--   Stochastic adoption-and-match model, Matches_Z, Assumption 1 and the expectation oracle of Definition 2
-- statement:
--   An outcome records, for each student $i$, whether $i$ adopted a nudge, the ranked list $i$ submits, and the program $i$ is matched to (if any). A model gives, for every allocation $X$, a probability mass function on outcomes, and the exogenous set of High-likelihood applicants of each program; in every outcome of positive probability lists have no repetitions and a student is matched only to a program on their own list. Student $i$ functionally applies to $j$ if $j$ is on the list and $i$ is not matched to a program ranked above $j$ (footnote 4). $\mathrm{Matches}_Z = \sum_{i,j} Z_{ij} 1\{\mu(i) = j\}$.
--
--   Assumption 1 (for $Z$ and $q$): $q(0) = 0$, $q$ is increasing and discretely concave, and under every allocation $X \subseteq Z$ student $i$ adopts with probability exactly $q(k_i(X))$, an adopter's list starts with a program $j$ with $X_{ij} = 1$, and a non-adopter's list contains no program $j$ with $Z_{ij} = 1$.
--
--   The expectation oracle (Definition 2): $O_j(X) = 1$ iff $\mathbb E[\#\text{High applicants functionally applying to and matched to } j] \ge L\, \mathbb E[\#\text{High applicants functionally applying to } j]$ and the same inequality holds for the students nudged to $j$ ($X_{ij} = 1$).
-- source:
--   arXiv:2610.08275v1, Section 3.2-3.3, Definitions 1-2, Assumption 1, footnote 4, pp. 6-7 (PDF 7-8)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA

/-!
# The stochastic adoption-and-match model (Chiang et al. 2026, Section 3.2, Assumption 1,
Definitions 1-2)

For every nudge allocation `X` the outcome is random.  An outcome records, for each student,
whether they adopted a nudge, the ranked list they submit, and the program they are matched to
(if any).  The law of the outcome under `X` is a probability mass function `law X`.  The match
is only required to be consistent with the lists (each student is matched to at most one
program, on their own list); the paper's deferred acceptance is one such match.  No
independence across students is assumed.

Expectations are `E[f] = ∑' ω, P(ω) f(ω)`; every integrand used below is a count bounded by
`|S|`, so these sums converge.
-/

namespace NudgeCongestion

open Finset

/-- One realization of the adoption, application and match process. -/
structure Outcome (S J : Type*) where
  /-- whether student `i` adopted a nudge -/
  adopted : S → Bool
  /-- the ranked list student `i` submits (most preferred first) -/
  ranking : S → List J
  /-- the program student `i` is matched to, if any -/
  matched : S → Option J

/-- Expectation of a real function under a probability mass function. -/
noncomputable def expect {Ω : Type*} (p : PMF Ω) (f : Ω → ℝ) : ℝ :=
  ∑' ω, (p ω).toReal * f ω

/-- Probability of an event under a probability mass function. -/
noncomputable def prob {Ω : Type*} (p : PMF Ω) (A : Ω → Prop) : ℝ := by
  classical
  exact expect p (fun ω => if A ω then 1 else 0)

/-- Program `a` is ranked strictly above program `b` on the list `l`. -/
def RankedAbove {J : Type*} [DecidableEq J] (l : List J) (a b : J) : Prop :=
  a ∈ l ∧ b ∈ l ∧ l.idxOf a < l.idxOf b

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

/-- Footnote 4: student `i` functionally applies to `j` in outcome `ω` when `j` is on `i`'s
list and `i` is not matched to a program ranked above `j`. -/
def FunctionallyApplies (ω : Outcome S J) (i : S) (j : J) : Prop :=
  j ∈ ω.ranking i ∧ ∀ j' : J, ω.matched i = some j' → ¬ RankedAbove (ω.ranking i) j' j

/-- The stochastic model: the law of the outcome under every allocation, the exogenous
High-likelihood applicant set of each program, and the standing properties of an outcome (ranked
lists have no repetitions; a student is matched only to a program on their own list). -/
structure MatchModel (S J : Type*) where
  /-- the law of the outcome under allocation `X` -/
  law : Finset (S × J) → PMF (Outcome S J)
  /-- the High-likelihood applicants of program `j` -/
  high : J → Finset S
  ranking_nodup : ∀ X ω, law X ω ≠ 0 → ∀ i, (ω.ranking i).Nodup
  matched_listed : ∀ X ω, law X ω ≠ 0 → ∀ i j, ω.matched i = some j → j ∈ ω.ranking i

/-- `Matches_Z` of one outcome: `∑_{i,j} Z_ij 1{μ(i) = j}`, the number of students matched to
a program `j` with `Z_ij = 1`. -/
noncomputable def matchesZ (Z : Finset (S × J)) (ω : Outcome S J) : ℕ := by
  classical
  exact (univ.filter (fun i : S => ∃ j, ω.matched i = some j ∧ (i, j) ∈ Z)).card

/-- `E[Matches_Z(X)]`. -/
noncomputable def expectedMatches (M : MatchModel S J) (Z : Finset (S × J))
    (X : Finset (S × J)) : ℝ :=
  expect (M.law X) (fun ω => (matchesZ Z ω : ℝ))

/-- Assumption 1 (adoption function) for the model `M`, the desirable matches `Z` and the
adoption function `q`: `q(0) = 0`, `q` is increasing and discretely concave, and for every
allocation `X ≤ Z`
* student `i` adopts with probability exactly `q(k_i(X))`;
* an adopter's list has at its top a program `j` with `X_ij = 1`;
* a non-adopter's list contains no desirable program (`Z_ij = 1`). -/
def Assumption1 (Z : Finset (S × J)) (q : ℕ → ℝ) (M : MatchModel S J) : Prop :=
  q 0 = 0 ∧ Monotone q ∧ DiscConcave q ∧
  ∀ X : Finset (S × J), X ⊆ Z →
    (∀ i : S, prob (M.law X) (fun ω => ω.adopted i = true) = q (numNudges X i)) ∧
    ∀ ω : Outcome S J, M.law X ω ≠ 0 → ∀ i : S,
      (ω.adopted i = true → ∃ j : J, (i, j) ∈ X ∧ (ω.ranking i).head? = some j) ∧
      (ω.adopted i = false → ∀ j ∈ ω.ranking i, (i, j) ∉ Z)

/-- Number of High-likelihood applicants of `j` who functionally apply to `j`. -/
noncomputable def highApplicants (M : MatchModel S J) (ω : Outcome S J) (j : J) : ℕ := by
  classical
  exact ((M.high j).filter (fun i => FunctionallyApplies ω i j)).card

/-- Number of High-likelihood applicants of `j` who functionally apply and are matched to `j`. -/
noncomputable def highAdmitted (M : MatchModel S J) (ω : Outcome S J) (j : J) : ℕ := by
  classical
  exact ((M.high j).filter (fun i => FunctionallyApplies ω i j ∧ ω.matched i = some j)).card

/-- Number of students nudged to `j` under `X` (`X_ij = 1`) who functionally apply to `j`. -/
noncomputable def nudgedApplicants (X : Finset (S × J)) (ω : Outcome S J) (j : J) : ℕ := by
  classical
  exact (univ.filter (fun i : S => (i, j) ∈ X ∧ FunctionallyApplies ω i j)).card

/-- Number of students nudged to `j` under `X` who functionally apply and are matched to `j`. -/
noncomputable def nudgedAdmitted (X : Finset (S × J)) (ω : Outcome S J) (j : J) : ℕ := by
  classical
  exact (univ.filter (fun i : S =>
    (i, j) ∈ X ∧ FunctionallyApplies ω i j ∧ ω.matched i = some j)).card

/-- Definition 2, the expectation constraint oracle: `O_j(X) = 1` iff, under the law of the
outcome for `X`, both acceptance-rate constraints of Definition 1 hold in expectation, with
numerator and denominator multiplied out:
`E[# High applicants admitted at j] ≥ L · E[# High applicants functionally applying to j]` and
`E[# nudged applicants admitted at j] ≥ L · E[# nudged applicants functionally applying to j]`. -/
noncomputable def expectationOracle (M : MatchModel S J) (L : ℝ) :
    Finset (S × J) → J → Bool := fun X j => by
  classical
  exact decide (
    L * expect (M.law X) (fun ω => (highApplicants M ω j : ℝ)) ≤
        expect (M.law X) (fun ω => (highAdmitted M ω j : ℝ)) ∧
    L * expect (M.law X) (fun ω => (nudgedApplicants X ω j : ℝ)) ≤
        expect (M.law X) (fun ω => (nudgedAdmitted X ω j : ℝ)))

end NudgeCongestion


