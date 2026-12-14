-- Prove2me | Definitions.hex_b7.hex_a4.Def_WSubmissionThreeSumTernaryCoverGenericProjection
-- name    : WSubmissionThreeSumTernaryCoverGenericProjection
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:28:50.764214+00:00
-- url     : https://prove2.me/theorems/b7a47a9a-cd57-52d3-8441-b15d1df0185c
-- title:
--   W module Submission.ThreeSum.TernaryCoverGenericProjection
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_a3.hex_9b.Def_WSubmissionThreeSumTernaryProjectionCells
import Definitions.hex_95.hex_cd.Def_WSubmissionThreeSumTernaryCoverLocal
import Mathlib.Tactic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

set_option maxHeartbeats 0
noncomputable section
namespace ThreeSum.TernaryCoverGenericProjection
open Finset TernaryJointType TernaryCoverLocal

variable {K : Type*} [Field K]

/-- A generic projection identifies the original admissible digit pair. -/
theorem generic_cell_unique {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : K) ≠ 0)
    (hsum : a+b ≠ 0) (heq : a ≠ b) (hhalf : 2*a ≠ b) (hdouble : a ≠ 2*b)
    (x y u v : Fin 3) (hxy : x.val+y.val ≤ 2) (huv : u.val+v.val ≤ 2)
    (h : a*(x.val : K)+b*(y.val : K) = a*(u.val : K)+b*(v.val : K)) :
    x = u ∧ y = v := by
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;> norm_num at hxy
  all_goals norm_num at huv
  all_goals norm_num at h
  all_goals norm_num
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

variable {L p : ℕ}

def mixedFiber (α π : DigitType) (a b : ZMod p) (q : Fin L → ZMod p) :
    Finset (LocalEdge L α π) :=
  univ.filter fun e => ∀ i, a*fieldLeft (p := p) e i+b*fieldRight e i = q i

/-- Generic full-word projection fibers contain at most one genuine edge. -/
theorem mixedFiber_generic_card_le_one [Fact p.Prime] (α π : DigitType)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    (hsum : a+b ≠ 0) (heq : a ≠ b) (hhalf : 2*a ≠ b) (hdouble : a ≠ 2*b)
    (q : Fin L → ZMod p) : (mixedFiber α π a b q).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro e he f hf
  have hpair (i : Fin L) : left e i = left f i ∧ right e i = right f i := by
    have h := ((mem_filter.mp he).2 i).trans ((mem_filter.mp hf).2 i).symm
    apply generic_cell_unique ha hb h2 hsum heq hhalf hdouble _ _ _ _ ?_ ?_ h
    · have hs := (edge_data e).2.2.2 i; have hq := (output e i).isLt; omega
    · have hs := (edge_data f).2.2.2 i; have hq := (output f i).isLt; omega
  apply endpoint_injective α π
  exact Prod.ext (funext fun i => (hpair i).1) (funext fun i => (hpair i).2)

end ThreeSum.TernaryCoverGenericProjection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


