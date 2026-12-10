-- Prove2me | Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
-- name    : Molnar2026SmithRandomBallot_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:44:25.999447+00:00
-- url     : https://prove2.me/theorems/3a3f99cb-7dc9-5ed4-bc3e-1c1ff489c482
-- title:
--   Profiles, majority, Smith set, Smith Random Ballot, axioms (A1) to (A8)
-- statement:
--   Candidates are elements of a type with decidable equality; an agenda is a Finset A; a profile of n voters gives each voter a ballot (a list, best first) which is a complete strict ranking of A. support R x y counts voters ranking x above y, Beats R x y means support R x y > support R y x. A set D is dominant if it is nonempty, inside A, and each member beats each member of A outside D; the Smith set is the set of candidates lying in every dominant set. top l S is the highest member of S on ballot l; srb R A x = (number of voters whose highest Smith candidate is x) / n, and randomBallot R A x = (number of voters ranking x first) / n. Lotteries are functions to Q, nonnegative, zero off A, summing to 1 over A. Also: restriction of ballots to a subset, adjacent swaps on one ballot, subordinate clones (every voter ranks c immediately above d), electoral rules for every electorate size, binary victories x > y (x elected with certainty on {x, y}), collectively possible winners, and the eight behavioral axioms (A1) to (A8); expected utility and utilities representing a ballot.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Sections 3 and 4 (majority, Smith set, the rule), Section 5 and Appendix B (domain and axioms (A1) to (A8)), Section 6 (expected utility)

import Mathlib

/-!
# Definitions for Molnar (2026), the Smith Random Ballot

G. Molnar, "The Smith Random Ballot", arXiv:2612.13214v1 (2026).

Candidates are elements of a type `α` with decidable equality; an agenda is a finite nonempty
`A : Finset α`. An electorate of size `n` is `Fin n`, and a profile `R : Profile α n` gives each
voter a ballot `R i : List α`, best candidate first. A ballot is a complete strict ranking of `A`
when it has no duplicates and contains exactly the candidates of `A` (`IsRanking`). The paper
assumes `n` odd (and at least 3 in Sections 4 and 5); the theorems state these hypotheses.

The Smith set is defined as the set of candidates that belong to every dominant set; since
dominant sets are nested, this is the smallest dominant set (proved in the mission as
`smith_isLeast_dominant`). A lottery on `A` is a function `p : α → ℚ`, nonnegative, zero off
`A`, with `∑ x ∈ A, p x = 1`. Lotteries on a smaller agenda are compared with lotteries on a
larger one by extension by zero, which is automatic for these functions.
-/

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

/-- A profile of `n` ballots; ballot `i` lists the candidates from best to worst. -/
abbrev Profile (α : Type*) (n : ℕ) := Fin n → List α

/-- `l` is a complete strict ranking of the agenda `A`. -/
def IsRanking (A : Finset α) (l : List α) : Prop := l.Nodup ∧ l.toFinset = A

/-- Every ballot of `R` is a complete strict ranking of `A`. -/
def IsProfileOn {n : ℕ} (A : Finset α) (R : Profile α n) : Prop := ∀ i, IsRanking A (R i)

/-- Ballot `l` ranks `x` above `y` (both on the ballot). -/
def Prefers (l : List α) (x y : α) : Prop := y ∈ l ∧ l.idxOf x < l.idxOf y

instance (l : List α) (x y : α) : Decidable (Prefers l x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Number of voters who rank `x` above `y`. -/
def support {n : ℕ} (R : Profile α n) (x y : α) : ℕ :=
  (Finset.univ.filter fun i => Prefers (R i) x y).card

/-- The pairwise majority margin `m_R(x, y)`. -/
def margin {n : ℕ} (R : Profile α n) (x y : α) : ℤ := (support R x y : ℤ) - support R y x

/-- Majority preference `x ≻_M y`: strictly more voters rank `x` above `y` than `y` above `x`. -/
def Beats {n : ℕ} (R : Profile α n) (x y : α) : Prop := support R y x < support R x y

instance {n : ℕ} (R : Profile α n) (x y : α) : Decidable (Beats R x y) :=
  inferInstanceAs (Decidable (_ < _))

/-- `D` is dominant in `A`: nonempty, contained in `A`, and every member of `D` beats every
member of `A` outside `D`. -/
def IsDominant {n : ℕ} (R : Profile α n) (A D : Finset α) : Prop :=
  D.Nonempty ∧ D ⊆ A ∧ ∀ x ∈ D, ∀ y ∈ A, y ∉ D → Beats R x y

instance {n : ℕ} (R : Profile α n) (A D : Finset α) : Decidable (IsDominant R A D) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The Smith set `Smith_A(R)`: the candidates of `A` lying in every dominant subset of `A`. -/
def smith {n : ℕ} (R : Profile α n) (A : Finset α) : Finset α :=
  A.filter fun x => ∀ D ∈ A.powerset, IsDominant R A D → x ∈ D

/-- `top_l(S)`: the highest-ranked member of `S` on ballot `l` (if any). -/
def top (l : List α) (S : Finset α) : Option α := l.find? (fun x => decide (x ∈ S))

/-- Number of voters whose highest-ranked member of `S` is `x`. -/
def topCount {n : ℕ} (R : Profile α n) (S : Finset α) (x : α) : ℕ :=
  (Finset.univ.filter fun i => top (R i) S = some x).card

/-- The Smith Random Ballot lottery: `SRB_A(R)(x) = #{i : top_{R_i}(Smith_A(R)) = x} / n`. -/
def srb {n : ℕ} (R : Profile α n) (A : Finset α) (x : α) : ℚ :=
  (topCount R (smith R A) x : ℚ) / n

/-- The ordinary random ballot: `#{i : top_{R_i}(A) = x} / n`. -/
def randomBallot {n : ℕ} (R : Profile α n) (A : Finset α) (x : α) : ℚ :=
  (topCount R A x : ℚ) / n

/-- `x` is a Condorcet winner of `A`: a member of `A` beating every other member. -/
def IsCondorcetWinner {n : ℕ} (R : Profile α n) (A : Finset α) (x : α) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, y ≠ x → Beats R x y

/-- `R` is full-Smith on `A`: its Smith set is the whole agenda. -/
def IsFullSmith {n : ℕ} (R : Profile α n) (A : Finset α) : Prop := smith R A = A

/-- `p` is a lottery on `A`. -/
def IsLottery (A : Finset α) (p : α → ℚ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∀ x, x ∉ A → p x = 0) ∧ ∑ x ∈ A, p x = 1

/-- The restriction `R|_B` of every ballot to `B`. -/
def restrict {n : ℕ} (R : Profile α n) (B : Finset α) : Profile α n :=
  fun i => (R i).filter fun x => decide (x ∈ B)

/-- `l'` arises from `l` by interchanging the adjacent candidates `a` (above) and `b`. -/
def IsAdjSwap (l l' : List α) (a b : α) : Prop :=
  ∃ p q : List α, l = p ++ a :: b :: q ∧ l' = p ++ b :: a :: q

/-- `R'` arises from `R` by interchanging adjacent candidates `a, b` on one ballot (in either
order). -/
def SwapOnOneBallot {n : ℕ} (R R' : Profile α n) (a b : α) : Prop :=
  ∃ i, (∀ j, j ≠ i → R' j = R j) ∧ (IsAdjSwap (R i) (R' i) a b ∨ IsAdjSwap (R i) (R' i) b a)

/-- `d` is a subordinate clone of `c`: every voter ranks `c` immediately above `d`. -/
def IsSubordinateClone {n : ℕ} (R : Profile α n) (c d : α) : Prop :=
  ∀ i, ∃ p q : List α, R i = p ++ c :: d :: q

/-- An electoral rule: for each electorate size `n`, agenda `A` and profile, a function giving
each candidate's winning probability. -/
abbrev Rule (α : Type*) := ∀ (n : ℕ), Finset α → Profile α n → α → ℚ

/-- The profile is admissible: odd electorate of size at least 3, nonempty agenda, every ballot a
complete strict ranking of the agenda. -/
def Admissible {n : ℕ} (A : Finset α) (R : Profile α n) : Prop :=
  Odd n ∧ 3 ≤ n ∧ A.Nonempty ∧ IsProfileOn A R

/-- `F` assigns a lottery on `A` to every admissible profile. -/
def IsLotteryRule (F : Rule α) : Prop :=
  ∀ (n : ℕ) (A : Finset α) (R : Profile α n), Admissible A R → IsLottery A (F n A R)

/-- Binary victory `x ▷_R y`: `x` is elected with certainty on the binary agenda `{x, y}` at the
restricted profile. -/
def BinBeats (F : Rule α) {n : ℕ} (R : Profile α n) (x y : α) : Prop :=
  F n {x, y} (restrict R {x, y}) x = 1

/-- Two profiles (possibly of different sizes, on the same agenda) have the same binary
judgments on `A`. -/
def SameBinary (F : Rule α) {n m : ℕ} (A : Finset α) (R : Profile α n) (R' : Profile α m) :
    Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (BinBeats F R x y ↔ BinBeats F R' x y)

/-- The collectively possible winners `W_A(T)` at the binary judgments of `R`: candidates with
positive probability at some admissible profile on `A`, of any odd size at least 3, with the
same binary judgments as `R`. -/
def CollPossible (F : Rule α) {n : ℕ} (A : Finset α) (R : Profile α n) (x : α) : Prop :=
  ∃ (m : ℕ) (R' : Profile α m), Admissible A R' ∧ SameBinary F A R R' ∧ 0 < F m A R' x

/-- The eight axioms (A1) to (A8) of Theorem 5.4 (stated in Appendix B). A binary victory
`x ▷ d` is between distinct candidates, so (A5) asks every supported `x` to differ from `d`. -/
structure BehavioralAxioms (F : Rule α) : Prop where
  anonymity : ∀ (n : ℕ) (A : Finset α) (R : Profile α n) (σ : Equiv.Perm (Fin n)),
    Admissible A R → F n A (R ∘ σ) = F n A R
  binary_resolute : ∀ (n : ℕ) (x y : α) (R : Profile α n), x ≠ y → Admissible {x, y} R →
    F n {x, y} R x = 1 ∨ F n {x, y} R y = 1
  binary_monotone : ∀ (n : ℕ) (x y : α) (R R' : Profile α n) (i : Fin n), x ≠ y →
    Admissible {x, y} R → F n {x, y} R x = 1 → R i = [y, x] → R' i = [x, y] →
    (∀ j, j ≠ i → R' j = R j) → F n {x, y} R' x = 1
  binary_dominance : ∀ (n : ℕ) (A : Finset α) (R : Profile α n) (x : α), Admissible A R →
    x ∈ A → (∀ y ∈ A, y ≠ x → BinBeats F R x y) → F n A R x = 1
  majority_exclusion : ∀ (n : ℕ) (A : Finset α) (R : Profile α n) (d : α), Admissible A R →
    2 ≤ A.card → d ∈ A →
    (∀ e ∈ A, e ≠ d → ∀ x, 0 < F n (A.erase e) (restrict R (A.erase e)) x →
      x ≠ d ∧ BinBeats F R x d) →
    F n A R d = 0
  collective_exclusion : ∀ (n : ℕ) (A : Finset α) (R : Profile α n) (x y : α), Admissible A R →
    x ∈ A → y ∈ A → x ≠ y → CollPossible F A R x → BinBeats F R y x → CollPossible F A R y
  locality : ∀ (n : ℕ) (A : Finset α) (R R' : Profile α n) (x y : α), Admissible A R →
    Admissible A R' → SwapOnOneBallot R R' x y →
    (∀ z, CollPossible F A R z ↔ CollPossible F A R' z) →
    ∀ z ∈ A, z ≠ x → z ≠ y → F n A R' z = F n A R z
  clone_contraction : ∀ (n : ℕ) (A : Finset α) (R : Profile α n) (x d : α), Admissible A R →
    x ∈ A → d ∈ A → IsSubordinateClone R x d →
    F n A R = F n (A.erase d) (restrict R (A.erase d))

/-- Expected utility of the lottery `p` on `A` for utility `u`. -/
def expUtil (A : Finset α) (u : α → ℚ) (p : α → ℚ) : ℚ := ∑ x ∈ A, u x * p x

/-- `u` represents the ranking `l`: higher-ranked candidates get strictly higher utility. -/
def Represents (l : List α) (u : α → ℚ) : Prop := ∀ x y, Prefers l x y → u y < u x

end Molnar2026SmithRandomBallot


