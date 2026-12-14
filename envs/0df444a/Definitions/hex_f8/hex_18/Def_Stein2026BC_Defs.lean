-- Prove2me | Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
-- name    : Stein2026BC_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:00:00.395998+00:00
-- url     : https://prove2.me/theorems/f81809d7-ba0e-52b6-b28e-18f91c8ca180
-- title:
--   Blackwell-Cover guessing: one-observation strategies and decision trees for two and three sets
-- statement:
--   Sets A j in different probability spaces (Omega j, P j). oneObsSuccess P A k: choose j uniformly among N, draw x from P j, guess j if x is in A j and otherwise one of the other N-1 sets uniformly; the value is the probability of guessing k (integral of the conditional success). oneObsMinSuccess: the same with the roles of in and out swapped (Corollary 1.1). bern p o = p or 1 - p (an observation in or out of a set of probability p). bcN p k: Theorem 1 as a decision tree. For two sets with a = P1(A1) > b = P2(A2): bc (one guess), stay a b tie (Stay on Success, two observations, tie-break success tie), switch a b tie (Switch on Failure), twoGuesses q (Strategy 3), threeMajority (Theorem 3), threeStopEarly (Corollary 3.1). For three sets a > b > c: trifectaNaive, trifectaOne (Section I), trifectaTwo (Section III).
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Theorem 1, Corollary 1.1, Sections II to IV

import Mathlib

/-!
# Definitions for Stein (2026), arXiv:2612.12502

"The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II".

Sets `A k` live in different probability spaces `(Ω k, P k)`. A guesser observes random
points and must name the set of largest (or smallest) probability, or the exact order of
three probabilities.

* `oneObsSuccess` and `oneObsMinSuccess` are the single-observation strategies of
  Theorem 1 and Corollary 1.1, written measure-theoretically: a uniformly chosen index `j`,
  one point `x ∼ P j`, and the conditional success probability of the guess given `x`,
  written with set indicators (in the set / in the complement).
* The multi-observation strategies (Sections II to IV) are written as decision trees over
  the membership outcomes of the observations. An observation from `P k` lies in `A k` with
  probability `P k (A k)`, independently of the other observations, so each branch has
  weight `bern p o` per observation. `iidPattern` relates this to the product measure.
-/

set_option autoImplicit false

namespace Stein2026BC

open MeasureTheory

/-- Weight of a membership outcome: `p` if the point is in the set, `1 - p` if not. -/
def bern (p : ℝ) (o : Bool) : ℝ := if o then p else 1 - p

/-- Theorem 1 strategy: choose `j` uniformly among `N` sets, draw `x ∼ P j`; if `x ∈ A j`
guess `j`, otherwise guess one of the other `N - 1` sets uniformly. The value is the
probability that the guess is `k`. -/
noncomputable def oneObsSuccess {N : ℕ} {Ω : Fin N → Type*} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) (A : ∀ j, Set (Ω j)) (k : Fin N) : ℝ :=
  ∑ j, (1 / (N : ℝ)) *
    ∫ x, ((A j).indicator (fun _ => if j = k then (1 : ℝ) else 0) x +
      (A j)ᶜ.indicator (fun _ => if j = k then (0 : ℝ) else 1 / ((N : ℝ) - 1)) x) ∂(P j)

/-- Corollary 1.1 strategy: as `oneObsSuccess`, but guess `j` when `x ∉ A j` (the chosen set
is declared the smallest) and a uniform other set when `x ∈ A j`. -/
noncomputable def oneObsMinSuccess {N : ℕ} {Ω : Fin N → Type*} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) (A : ∀ j, Set (Ω j)) (k : Fin N) : ℝ :=
  ∑ j, (1 / (N : ℝ)) *
    ∫ x, ((A j)ᶜ.indicator (fun _ => if j = k then (1 : ℝ) else 0) x +
      (A j).indicator (fun _ => if j = k then (0 : ℝ) else 1 / ((N : ℝ) - 1)) x) ∂(P j)

/-- The Theorem 1 strategy in decision-tree form, with set probabilities `p`. -/
noncomputable def bcN {N : ℕ} (p : Fin N → ℝ) (k : Fin N) : ℝ :=
  ∑ j, ∑ o : Bool, (1 / (N : ℝ)) * bern (p j) o *
    (if o then (if j = k then 1 else 0) else (if j = k then 0 else 1 / ((N : ℝ) - 1)))

/-- Probabilities of the two sets, `a = P₁(A₁)` and `b = P₂(A₂)`; index `0` is `A₁`. -/
def pr2 (a b : ℝ) : Fin 2 → ℝ := ![a, b]

/-- The other index of `Fin 2`. -/
def other (t : Fin 2) : Fin 2 := if t = 0 then 1 else 0

/-- Indicator that index `t` is `A₁`, the set a correct guess names when `a > b`. -/
def hit (t : Fin 2) : ℝ := if t = 0 then 1 else 0

/-- Single Blackwell-Cover guess between two sets (Theorem 1 with `N = 2`): success means
naming `A₁`. -/
noncomputable def bc (a b : ℝ) : ℝ := bcN (pr2 a b) 0

/-- Stay on Success with two observations from the chosen set; `tie` is the success
probability of the tie-break used when exactly one observation is in the target set
(`1/2` for a fair coin, Strategy 1; `bc a b` for Theorem 4). -/
noncomputable def stay (a b tie : ℝ) : ℝ :=
  ∑ t : Fin 2, ∑ o₁ : Bool, ∑ o₂ : Bool,
    (1 / 2) * bern (pr2 a b t) o₁ * bern (pr2 a b t) o₂ *
      (if o₁ && o₂ then hit t else if !o₁ && !o₂ then hit (other t) else tie)

/-- Switch on Failure with two observations: the second observation is taken from the same
set after a success and from the other set after a failure; the second target set is named
if the second observation is in it, otherwise the tie-break `tie` is used (`1/2` for
Strategy 2, `bc a b` for Theorem 5). -/
noncomputable def switch (a b tie : ℝ) : ℝ :=
  ∑ t : Fin 2, ∑ o₁ : Bool, ∑ o₂ : Bool,
    (1 / 2) * bern (pr2 a b t) o₁ *
      bern (pr2 a b (if o₁ then t else other t)) o₂ *
      (if o₂ then hit (if o₁ then t else other t) else tie)

/-- Strategy 3: two independent Blackwell-Cover guesses, each correct with probability `q`;
agreeing guesses are kept and a fair coin settles disagreement. -/
noncomputable def twoGuesses (q : ℝ) : ℝ :=
  ∑ g₁ : Bool, ∑ g₂ : Bool, bern q g₁ * bern q g₂ *
    (if g₁ = g₂ then (if g₁ then 1 else 0) else 1 / 2)

/-- Theorem 3 strategy: three observations from an equiprobably chosen set; name it if at
least two observations are in it, otherwise name the other set. -/
noncomputable def threeMajority (a b : ℝ) : ℝ :=
  ∑ t : Fin 2, ∑ o₁ : Bool, ∑ o₂ : Bool, ∑ o₃ : Bool,
    (1 / 2) * bern (pr2 a b t) o₁ * bern (pr2 a b t) o₂ * bern (pr2 a b t) o₃ *
      (if 2 ≤ o₁.toNat + o₂.toNat + o₃.toNat then hit t else hit (other t))

/-- Corollary 3.1 strategy: stop after two observations that agree; otherwise take a third
observation, which decides. -/
noncomputable def threeStopEarly (a b : ℝ) : ℝ :=
  ∑ t : Fin 2, ∑ o₁ : Bool, ∑ o₂ : Bool,
    (1 / 2) * bern (pr2 a b t) o₁ * bern (pr2 a b t) o₂ *
      (if o₁ && o₂ then hit t else if !o₁ && !o₂ then hit (other t) else
        ∑ o₃ : Bool, bern (pr2 a b t) o₃ * (if o₃ then hit t else hit (other t)))

/-- Probabilities of three sets with `a > b > c`; index `0, 1, 2` is largest, middle,
smallest. -/
def pr3 (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]

/-- Trifecta with one observation, straightforward version: a Theorem 1 guess for the
largest, then a fair coin to order the other two. -/
noncomputable def trifectaNaive (a b c : ℝ) : ℝ := (1 / 2) * bcN (pr3 a b c) 0

/-- Trifecta with one observation (Section I): choose a set uniformly and observe; if the
point is in it, declare it largest, else smallest; a fair coin orders the other two. Success
requires the declared position to be right and the coin to be right. -/
noncomputable def trifectaOne (a b c : ℝ) : ℝ :=
  ∑ t : Fin 3, ∑ o : Bool, (1 / 3) * bern (pr3 a b c t) o *
    (if (o && decide (t = 0)) || (!o && decide (t = 2)) then 1 / 2 else 0)

/-- Trifecta with two observations (Section III): as `trifectaOne`, but the other two sets are
ordered by a Blackwell-Cover guess (one more observation) instead of a coin. -/
noncomputable def trifectaTwo (a b c : ℝ) : ℝ :=
  ∑ t : Fin 3, ∑ o : Bool, (1 / 3) * bern (pr3 a b c t) o *
    (if o && decide (t = 0) then bc b c else if !o && decide (t = 2) then bc a b else 0)

end Stein2026BC


