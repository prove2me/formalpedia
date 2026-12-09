-- Prove2me | Definitions.hex_56.hex_72.Def_Helfgott_GRHPlatt
-- name    : Helfgott_GRHPlatt
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T08:17:48.441374+00:00
-- url     : https://prove2.me/theorems/56724e5b-51b0-5857-b750-dcc103425456
-- title:
--   GRH up to height T, and Platt's GRH verification up to 1e8/q
-- statement:
--   GRHUpTo χ T asserts every nontrivial zero of L(s,χ) with |im| ≤ T lies on the critical line; PlattGRH is Platt's verified numerical statement: matching heights 1e8/q (odd q ≤ 3e5) and max(1e8/q, 200+7.5e7/q) (even q ≤ 4e5).
-- source:
--   [H] §9.6, D. Platt (Theorem 7.1)

import Mathlib
import Mathlib.NumberTheory.LSeries.DirichletContinuation

open Real

namespace Helfgott

/-- GRH for `L(s, χ)` up to height `T`: every zero with `0 < re < 1` and `|im| ≤ T` lies on the
critical line. -/
def GRHUpTo {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Prop :=
  ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T → ρ.re = 1 / 2

/-- Platt's numerical verification of GRH (D. Platt, Thm 7.1; [H, §9.6]): for every primitive
character of conductor `q`, GRH holds up to height `1e8 / q` when `q ≤ 3·10⁵` is odd, and up to
height `max (1e8 / q) (200 + 7.5e7 / q)` when `q ≤ 4·10⁵` is even. -/
def PlattGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 1e8 / q → ρ.re = 1 / 2) ∧
    (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ max (1e8 / q : ℝ) (200 + 7.5e7 / q) → ρ.re = 1 / 2)

end Helfgott


