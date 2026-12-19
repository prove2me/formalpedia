-- Prove2me | Definitions.hex_f0.hex_c3.Def_P02_IntegerIntervalSumsModel
-- name    : P02_IntegerIntervalSumsModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:04:20.64114+00:00
-- url     : https://prove2.me/theorems/f0c342dc-3a6d-5517-9d67-85112a170f59
-- title:
--   Feasible sums of finite lists of closed integer intervals
-- statement:
--   A feasible target is obtained by choosing one integer in each listed interval and subtracting it from the remaining target, ending at zero. The lower and upper totals sum the respective endpoints.
-- source:
--   Historical P13 workbench A/p02-integer-interval-projection/Code.lean, P02Intervals.feasible_iff (source SHA-256 46d9106611f87ad1a613355d3152e61b323abc74d97ac40a82d111397e201383); scope from PROOF-SCOPE.md.

import Mathlib.Data.Int.Basic

namespace P02Intervals

def feasible : List (ℤ × ℤ) → ℤ → Prop
  | [], t => t = 0
  | (lo, hi) :: bs, t => ∃ x : ℤ, lo ≤ x ∧ x ≤ hi ∧ feasible bs (t - x)

def lower : List (ℤ × ℤ) → ℤ
  | [] => 0
  | b :: bs => b.1 + lower bs

def upper : List (ℤ × ℤ) → ℤ
  | [] => 0
  | b :: bs => b.2 + upper bs

def Statement : Prop :=
  ∀ {bs : List (ℤ × ℤ)}, (∀ b ∈ bs, b.1 ≤ b.2) → ∀ t : ℤ,
    feasible bs t ↔ lower bs ≤ t ∧ t ≤ upper bs

end P02Intervals


