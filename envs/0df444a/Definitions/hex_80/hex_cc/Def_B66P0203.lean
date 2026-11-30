-- Prove2me | Definitions.hex_80.hex_cc.Def_B66P0203
-- name    : B66P0203
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:27:18.133167+00:00
-- url     : https://prove2.me/theorems/80cc85c8-213c-5a12-8412-66b9b05408f6
-- title:
--   Adaptive query trees for weight guessing
-- statement:
--   Queries delete coordinates; leaves are distributions over unread Hamming weights; mixture nodes use arbitrary independent Bernoulli randomization.
-- source:
--   Formalized research result, inventory entry P02-03.

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

open scoped BigOperators
open Set
noncomputable section

namespace BinomialMode

/-- The probability mass at `j` for a binomial random variable with `r` trials. -/
def modeMass (r j : ℕ) (p : ℝ) : ℝ :=
  (r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j)

def switch (r j : ℕ) : ℝ := (j:ℝ)/(r+1)

def switchMass (r j : ℕ) : ℝ := modeMass r j (switch r j)

def center (r : ℕ) : ℕ := (r+1)/2

end BinomialMode

open scoped BigOperators
open Set
noncomputable section

namespace GuessWeight

abbrev Bits (n : ℕ) := Fin n → Bool

def bit (b : Bool) : ℕ := if b then 1 else 0

def count {n : ℕ} (x : Bits n) : ℕ := ∑ i,bit (x i)

def chance (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def inputWeight (p : ℝ) {n : ℕ} (x : Bits n) : ℝ := ∏ i,chance p (x i)

def Guess (r : ℕ) := {g : Fin (r+1)→ℝ // (∀ i,0≤g i) ∧ ∑ i,g i=1}

/-- `n` is the number of queries still to be made; `r` is how many bits are
never revealed. Each query deletes its coordinate, so queries cannot repeat.
A leaf guesses the remaining contribution to the total Hamming weight. -/
inductive ReadTree (r : ℕ) : ℕ→Type where
  | guess : Guess r → ReadTree r 0
  | query {n : ℕ} : Fin ((r+n)+1) → ReadTree r n → ReadTree r n → ReadTree r (n+1)
  | mix {n : ℕ} : {p : ℝ // p∈Icc (0:ℝ) 1} → ReadTree r n → ReadTree r n → ReadTree r n

theorem count_le {n : ℕ} (x : Bits n) : count x≤n := by
  unfold count
  calc
    _ ≤ ∑ _i : Fin n, (1:ℕ) := Finset.sum_le_sum (fun i _ => by unfold bit; split <;> omega)
    _ = n := by simp

def countIndex {n : ℕ} (x : Bits n) : Fin (n+1) :=
  ⟨count x,Nat.lt_succ_of_le (count_le x)⟩

def ReadTree.score {r n : ℕ} (T : ReadTree r n) : Bits (r+n)→ℝ :=
  match T with
  | .guess g => fun x => g.val (countIndex x)
  | .query i L H => fun x =>
    if x i then H.score (fun j => x (i.succAbove j)) else L.score (fun j => x (i.succAbove j))
  | .mix p L H => fun x => (1-p.val)*L.score x+p.val*H.score x
termination_by structural T

end GuessWeight


