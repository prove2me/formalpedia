-- Prove2me | Definitions.hex_65.hex_5e.Def_WeightedOrderAlignment
-- name    : WeightedOrderAlignment
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-29T12:22:32.88972+00:00
-- url     : https://prove2.me/theorems/655e9a16-1d77-4e5b-86f8-0802bb007bec
-- title:
--   Rank sequence weighted order alignment
-- statement:
--   Represent the two variable orders by (second-order rank, nonnegative weight) pairs. Aligned retained variables have strictly increasing ranks.
-- source:
--   TradeCatLabs P08 2026, revision d537951f10171dc0390d68317485d3b2b7b284ad, history/P08.jsonl line 145; prompt: 若固定不同变量有不同非负代价

import Std

/-! A rank list records the second-order rank of each variable in first-order
order. A retained subsequence is aligned exactly when those ranks increase. -/
namespace WeightedOrderAlignment

/-- Possible retained weights. Positions follow the first order; ranks must
increase strictly in the second. `lo` is the smallest next admissible rank. -/
inductive Feasible : Nat → List (Nat × Nat) → Nat → Prop where
  | nil (lo) : Feasible lo [] 0
  | skip {lo r w xs v} : Feasible lo xs v → Feasible lo ((r,w)::xs) v
  | take {lo r w xs v} : lo ≤ r → Feasible (r+1) xs v → Feasible lo ((r,w)::xs) (w+v)

def totalWeight (items : List (Nat × Nat)) : Nat :=
  items.foldr (fun x acc => x.2 + acc) 0

/-- Minimum discarded weight, from the independent keep/delete recurrence. -/
def minDiscard (items : List (Nat × Nat)) (lower : Nat) : Nat :=
  match items with
  | [] => 0
  | (rank, weight) :: tail =>
      if lower ≤ rank then min (weight + minDiscard tail lower) (minDiscard tail (rank+1))
      else weight + minDiscard tail lower

/-- Maximum retained weight, from its own keep/skip recurrence. -/
def maxRetain (items : List (Nat × Nat)) (lower : Nat) : Nat :=
  match items with
  | [] => 0
  | (rank, weight) :: tail =>
      if lower ≤ rank then max (maxRetain tail lower) (weight + maxRetain tail (rank+1))
      else maxRetain tail lower

/-- The public optimizers start before every natural-number rank. -/
def minimumDiscardedWeight (items : List (Nat × Nat)) : Nat := minDiscard items 0
def maximumCommonSubsequenceWeight (items : List (Nat × Nat)) : Nat := maxRetain items 0

end WeightedOrderAlignment


