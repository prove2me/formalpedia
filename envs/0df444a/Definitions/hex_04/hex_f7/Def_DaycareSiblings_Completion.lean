-- Prove2me | Definitions.hex_04.hex_f7.Def_DaycareSiblings_Completion
-- name    : DaycareSiblings_Completion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:27.610558+00:00
-- url     : https://prove2.me/theorems/04f78fd9-8b47-57ec-b8ea-23e506d2c715
-- title:
--   Completion of sibling preference reports (Appendix A)
-- statement:
--   Let new-applicant siblings $1,\dots,n$ be indexed from oldest to youngest, with ROLs $L_1,\dots,L_n$ and a processing rule. The system builds the completed ordering in three steps.
--
--   1. Enumerate $(L_1\cup\{\emptyset\})\times\dots\times(L_n\cup\{\emptyset\})$.
--   2. Drop the all-unassigned tuple and the tuples violating the rule. *Full* requires that all or none are placed, $W_f(\delta)\in\{0,n\}$. *Joint* requires all placed children at one facility, $S_f(\delta)=W_f(\delta)$.
--   3. Sort in descending lexicographic order of
--   $$s_f(\delta)=\Big(W_f(\delta),\,S_f(\delta),\,-\prod_c r_c(\delta(c)),\,-r_1(\delta(1)),\,-r_2(\delta(2)),\dots\Big).\tag{5}$$
--
--   Here $W_f$ is the number placed, $S_f$ the largest number placed together, and $r_c(d)$ the rank of $d$ on $L_c$, with $r_c(\emptyset)=r_c(\text{unlisted})=99$. The all-unassigned tuple follows last, as the outside option.
--
--   **Formalization Note.** A tuple is a map $\mathrm{Fin}\,n\to\mathrm{Option}\,D$ with `none` $=\emptyset$. The sort is a stable insertion sort on the integer key list. $S_f$ is computed over the placed children's facilities, which equals the paper's maximum over licensed facilities. The transfer applicants' status-quo fallback is not modelled; the example concerns new applicants.
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Appendix A, equation (5), p. 37–38

import Mathlib
import Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports

/-!
# Completion of sibling preference reports (Appendix A)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Appendix A, pp. 37–38 (PDF 38–39).

For new-applicant siblings `1, …, n` (indexed from oldest to youngest) with ROLs `L_1, …, L_n` and a
processing rule, the assignment system
1. enumerates the Cartesian product `(L_1 ∪ {∅}) × ⋯ × (L_n ∪ {∅})`;
2. removes the all-unassigned tuple and the tuples that violate the processing rule
   (full: `W_f(δ) ∈ {0, n}`; joint: all placed children at one facility, `S_f(δ) = W_f(δ)`);
3. sorts the remaining tuples in descending lexicographic order of
   `s_f(δ) = (W_f(δ), S_f(δ), −∏_c r_c(δ(c)), −r_1(δ(1)), −r_2(δ(2)), …)`   (5),
   where `r_c(d)` is the rank of `d` on `L_c` and `r_c(∅) = r_c(unlisted) = 99`;
and the all-unassigned tuple `(∅, …, ∅)` follows as the outside option.

A tuple is `δ : Fin n → Option D`, with `none` standing for `∅` (no new placement).
-/

namespace DaycareSiblings

variable {D : Type*} [DecidableEq D]

/-- The Cartesian product of the lists `Ls 0, …, Ls (n−1)`, as a list of tuples. -/
def cartesian {α : Type*} : (n : ℕ) → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | n + 1, Ls => (Ls 0).flatMap (fun a => (cartesian n (fun i => Ls i.succ)).map (Fin.cons a))

/-- The options of one new applicant: the facilities on its ROL, and `∅` (`none`). -/
def options (L : List D) : List (Option D) := L.map some ++ [none]

/-- The rank `r_c(d)` of `d` on `L` (`1` for the top entry); `99` for `∅` and for unlisted
facilities. -/
def rank (L : List D) : Option D → ℕ
  | none => 99
  | some d => if d ∈ L then L.idxOf d + 1 else 99

/-- `W_f(δ)`: the number of children placed. -/
def numPlaced {n : ℕ} (δ : Fin n → Option D) : ℕ :=
  ((List.finRange n).filter (fun c => δ c ≠ none)).length

/-- `S_f(δ)`: the largest number of children placed together at one facility. (The paper takes the
maximum over licensed facilities `d`; only facilities occurring in `δ` contribute, so the maximum
runs over the placed children's facilities.) -/
def maxTogether {n : ℕ} (δ : Fin n → Option D) : ℕ :=
  (List.finRange n).foldr
    (fun c acc => max acc
      (if δ c = none then 0 else ((List.finRange n).filter (fun c' => δ c' = δ c)).length)) 0

/-- `∏_c r_c(δ(c))`. -/
def rankProduct {n : ℕ} (Ls : Fin n → List D) (δ : Fin n → Option D) : ℕ :=
  (List.finRange n).foldr (fun c acc => rank (Ls c) (δ c) * acc) 1

/-- The sort key `s_f(δ) = (W_f(δ), S_f(δ), −∏_c r_c(δ(c)), −r_1(δ(1)), −r_2(δ(2)), …)` of (5),
as a list of integers compared lexicographically. -/
def sortKey {n : ℕ} (Ls : Fin n → List D) (δ : Fin n → Option D) : List ℤ :=
  (numPlaced δ : ℤ) :: (maxTogether δ : ℤ) :: (-(rankProduct Ls δ : ℤ)) ::
    (List.finRange n).map (fun c => -(rank (Ls c) (δ c) : ℤ))

/-- A tuple satisfies the processing rule `m` (Table 6, p. 37): under *full*, all applying children
are placed or none is; under *joint*, all placed children attend the same facility. -/
def satisfiesRule {n : ℕ} (m : ProcessingRule) (δ : Fin n → Option D) : Bool :=
  (m.2 = FullPartial.«partial» || numPlaced δ = 0 || numPlaced δ = n) &&
  (m.1 = JointSplit.split || maxTogether δ = numPlaced δ)

/-- The acceptable tuples: the enumerated tuples, minus the all-unassigned tuple and minus the tuples
violating the processing rule. -/
def acceptable {n : ℕ} (m : ProcessingRule) (Ls : Fin n → List D) : List (Fin n → Option D) :=
  (cartesian n (fun c => options (Ls c))).filter
    (fun δ => numPlaced δ ≠ 0 && satisfiesRule m δ)

/-- The **completed ordering** of Appendix A (most preferred first): the acceptable tuples sorted in
descending lexicographic order of `s_f(δ)`, followed by the all-unassigned outside option
`(∅, …, ∅)`. -/
def completion {n : ℕ} (m : ProcessingRule) (Ls : Fin n → List D) : List (Fin n → Option D) :=
  (acceptable m Ls).insertionSort (fun δ δ' => sortKey Ls δ' ≤ sortKey Ls δ) ++ [fun _ => none]

end DaycareSiblings


