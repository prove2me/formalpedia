-- Prove2me | Definitions.hex_9a.hex_cd.Def_B66S0305
-- name    : B66S0305
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:41:15.675314+00:00
-- url     : https://prove2.me/theorems/9acd4cdb-234a-51dc-9e55-298519a503f3
-- title:
--   Finite integer tail optimization
-- statement:
--   Moment pairs, finite laws on a centered integer interval, maximizing tail mass, and total variation of laws.
-- source:
--   Formalized research result, inventory entry S03-05.

import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.DeriveFintype

noncomputable section
open scoped BigOperators

namespace IntegerTail

abbrev Moment := ℝ × ℝ
abbrev Weights := ℤ → ℝ

def allowed (t L : ℕ) : Finset ℤ := Finset.Icc (-(t:ℤ)) (L:ℤ)

structure Law (t L : ℕ) where
  mass : Weights
  nonneg : ∀ j, 0≤mass j
  outside : ∀ j∉allowed t L, mass j=0
  total : (∑ j∈allowed t L,mass j)=1

def moment (t L : ℕ) (p : Weights) : Moment :=
  (∑ j∈allowed t L,p j*(j:ℝ),∑ j∈allowed t L,p j*(j:ℝ)^2)

def tail (t L : ℕ) (p : Weights) : ℝ :=
  ∑ j∈allowed t L,p j * (if 0≤j then 1 else 0)

def tv (t L : ℕ) (p q : Weights) : ℝ :=
  (∑ j∈allowed t L,|p j-q j|)/2

def feasible (t L : ℕ) (z : Moment) : Prop := ∃ p : Law t L, moment t L p.mass=z

def optimal {t L : ℕ} (z : Moment) (p : Law t L) : Prop :=
  moment t L p.mass=z ∧ ∀ q : Law t L, moment t L q.mass=z → tail t L q.mass≤tail t L p.mass

inductive Cell (t L : ℕ)
  | middle
  | left (j : Fin (t-1))
  | right (j : Fin (L-1))
  deriving DecidableEq, Fintype

variable {t L : ℕ}

def endpoints : Cell t L → ℤ × ℤ
  | .middle => (-(t:ℤ),(L:ℤ))
  | .left j => (-(j.val+2:ℤ),-(j.val+1:ℤ))
  | .right j => (j.val+1,j.val+2)

def first (u v : ℤ) (z : Moment) : ℝ :=
  ((v:ℝ)*z.1-z.2)/((u:ℝ)*((v:ℝ)-(u:ℝ)))

def second (u v : ℤ) (z : Moment) : ℝ :=
  (z.2-(u:ℝ)*z.1)/((v:ℝ)*((v:ℝ)-(u:ℝ)))

def mass3 (u v : ℤ) (a b : ℝ) (j : ℤ) : ℝ :=
  if j=u then a else if j=v then b else if j=0 then 1-a-b else 0

def inCell (c : Cell t L) (z : Moment) : Prop :=
  let u := (endpoints c).1
  let v := (endpoints c).2
  0≤first u v z ∧ 0≤second u v z ∧ first u v z+second u v z≤1

def result (c : Cell t L) (z : Moment) : Weights :=
  let u := (endpoints c).1
  let v := (endpoints c).2
  mass3 u v (first u v z) (second u v z)

def loss (z w : Moment) : ℝ := 2*|w.1-z.1|+|w.2-z.2|

end IntegerTail


