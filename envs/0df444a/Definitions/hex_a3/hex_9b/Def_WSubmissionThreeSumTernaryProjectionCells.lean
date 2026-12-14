-- Prove2me | Definitions.hex_a3.hex_9b.Def_WSubmissionThreeSumTernaryProjectionCells
-- name    : WSubmissionThreeSumTernaryProjectionCells
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:28:24.761763+00:00
-- url     : https://prove2.me/theorems/a39b18e3-81bf-53d4-925a-1f4d0fceb2d6
-- title:
--   W module Submission.ThreeSum.TernaryProjectionCells
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Mathlib.Tactic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace ThreeSum.TernaryProjectionCells
variable {K : Type*} [Field K]

/-- Ordered images of (0,0),(0,1),(1,0),(0,2),(1,1),(2,0). -/
def projectedCell (a b : K) : Fin 6 → K := ![0,b,a,2*b,a+b,2*a]

theorem generic_projection_injective {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : K) ≠ 0)
    (hsum : a+b ≠ 0) (heq : a ≠ b) (hhalf : 2*a ≠ b) (hdouble : a ≠ 2*b) :
    Function.Injective (projectedCell a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [projectedCell] at h ⊢
  all_goals try simp only [h2, or_false, false_or] at h
  all_goals first
    | (apply ha; linear_combination h)
    | (apply ha; linear_combination -h)
    | (apply hb; linear_combination h)
    | (apply hb; linear_combination -h)
    | (apply hsum; linear_combination h)
    | (apply hsum; linear_combination -h)
    | (apply heq; linear_combination h)
    | (apply heq; linear_combination -h)
    | (apply hhalf; linear_combination h)
    | (apply hhalf; linear_combination -h)
    | (apply hdouble; linear_combination h)
    | (apply hdouble; linear_combination -h)

theorem collision_classification {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : K) ≠ 0)
    {i j : Fin 6} (hij : i ≠ j) (h : projectedCell a b i = projectedCell a b j) :
    a+b = 0 ∨ a = b ∨ 2*a = b ∨ a = 2*b := by
  by_contra hn
  push_neg at hn
  exact hij (generic_projection_injective ha hb h2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 h)

end ThreeSum.TernaryProjectionCells
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


