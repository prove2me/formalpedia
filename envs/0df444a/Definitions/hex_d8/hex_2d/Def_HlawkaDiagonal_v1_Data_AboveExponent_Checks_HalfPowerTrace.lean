-- Prove2me | Definitions.hex_d8.hex_2d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_HalfPowerTrace
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_HalfPowerTrace
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T03:52:48.25796+00:00
-- url     : https://prove2.me/theorems/d82d89e6-3a13-5eff-87c5-5c3002a165eb
-- title:
--   Arithmetic checker interface: HalfPowerTrace
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/HalfPowerTrace.lean; Git blob c477ed33b37d59f8d9902e0ce8f64298f9439525; source SHA-256 d1847d28e3f26a4d56da7ced10f0385dd98487214407f51abf60f3ef4a347da4; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
open HlawkaSchatten.BelowExponent.Vertex

open RationalInterval

def bitValue : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitValue bs

def traceFinish (I : RatBounds) : List (Bool × RatBounds) → RatBounds
  | [] => I
  | (_, J) :: ts => traceFinish J ts

def traceCheck (X I : RatBounds) : List (Bool × RatBounds) → Bool
  | [] => validCheck X && validCheck I && decide (0 ≤ X.lo ∧ 0 ≤ I.lo)
  | (b, J) :: ts =>
      (validCheck X && validCheck I && decide (0 ≤ X.lo ∧ 0 ≤ I.lo)) &&
      (RationalPower.rootFence (if b then I.mul X else I) 1 2 J.lo J.hi &&
        traceCheck X J ts)

def natPowerBounds (X : RatBounds) : ℕ → RatBounds
  | 0 => RatBounds.point 1
  | n + 1 => (natPowerBounds X n).mul X

def dyadicOutput (X : RatBounds) (h : ℕ) (ts : List (Bool × RatBounds)) : RatBounds :=
  (natPowerBounds X h).mul (traceFinish (RatBounds.point 1) ts)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace


