-- Prove2me | Definitions.hex_a7.hex_b6.Def_B66P0201
-- name    : B66P0201
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:26:57.165342+00:00
-- url     : https://prove2.me/theorems/a7b65147-8368-5c32-b9e4-e88c02c54a46
-- title:
--   Finite posterior recovery policies and exact full-recovery cost
-- statement:
--   A policy either guesses a consistent word or queries an unobserved coordinate, with two continuations according to its sign. The full policy stops exactly when either sign is exhausted. Policies with nonconsistent guesses can only lose success.
-- source:
--   Formalized research result, inventory entry P02-01.

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic

noncomputable section
namespace TwoClassRecovery

/-- Remaining negative and positive item counts are k and l. Under the
    uniform posterior, an unqueried position's response probabilities are
    proportional to these counts. The tree needs only the two continuations:
    all possible labels of the next unqueried position give the same posterior
    up to a permutation. At a leaf, recovery guesses one consistent input. -/
inductive Policy : Nat → Nat → Type
  | guess {k l} : Policy k l
  | ask {k l} : Policy k (l+1) → Policy (k+1) l → Policy (k+1) (l+1)

def guessRate (k l : ℕ) : ℝ := 1 / ((k+l).choose k : ℝ)
def fullCost (k l : ℕ) : ℝ := (k:ℝ) + l - (k:ℝ)/(l+1) - (l:ℝ)/(k+1)
def slope (k l : ℕ) : ℝ := (1-guessRate k l) / fullCost k l

def negativeRate (k l : ℕ) : ℝ := (k:ℝ)/((k:ℝ)+l)
def positiveRate (k l : ℕ) : ℝ := (l:ℝ)/((k:ℝ)+l)

def performance : {k l : ℕ} → Policy k l → ℝ × ℝ
  | k,l,.guess => (0,guessRate k l)
  | k+1,l+1,.ask left right =>
    let A := negativeRate (k+1) (l+1); let B := positiveRate (k+1) (l+1)
    let c := performance left; let d := performance right
    (1+A*c.1+B*d.1,A*c.2+B*d.2)

def full : (k l : ℕ) → Policy k l
  | 0,_ => .guess
  | _+1,0 => .guess
  | k+1,l+1 => .ask (full k (l+1)) (full (k+1) l)
termination_by k l => k+l

def envelope (k l : ℕ) (budget : ℝ) : ℝ := min 1 (guessRate k l + slope k l*budget)

end TwoClassRecovery


