-- Prove2me | Definitions.hex_98.hex_5a.Def_WSubmissionThreeSumLightPairSearchProgram
-- name    : WSubmissionThreeSumLightPairSearchProgram
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:20:17.381532+00:00
-- url     : https://prove2.me/theorems/985a0f25-e6c6-51d9-8808-149d4226193b
-- title:
--   W module Submission.ThreeSum.LightPairSearchProgram
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_c6.Def_WSubmissionThreeSumLightPairSearchMain
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightPairSearch
open Light
variable {lim : Limits}

def program (predicates : Program) (pPred : ℕ) : Program :=
  predicates++[rowBody pPred,body predicates.length]

/-- The arbitrary predicate library is physically included in the program.
Every call uses its proved execution time and preserves its memory invariant. -/
theorem program_meets (predicates : Program) (pPred : ℕ) {q ctx T d : ℕ}
    (good : ℕ → ℕ → Prop) [DecidableRel good] (I : (ℕ → ℤ) → Prop)
    (hq : 0<q) (μ : ℕ → ℤ) (hI : I μ)
    (hword : ((q*q+q+ctx+20 : ℕ) : ℤ) ≤ lim.word)
    (hd : d+1<lim.depth)
    (hpred : ∀ u<q, ∀ v<q, ∀ ν, I ν → Meets lim predicates pPred (d+2) [u,v,ctx] ν T
      (fun r ξ => r=(if good u v then 1 else 0) ∧ I ξ)) :
    Meets lim (program predicates pPred) (predicates.length+1) d [q,ctx] μ
      (q*q*(T+200)+100)
      (fun r ν => r=(first (goodCode q good) (q*q) : ℤ) ∧ I ν) := by
  have hmain : (program predicates pPred)[predicates.length+1]?=some (body predicates.length) := by
    simp [program,List.getElem?_append_right]
  have hrow : (program predicates pPred)[predicates.length]?=some (rowBody pPred) := by
    simp [program,List.getElem?_append_right]
  have hc := meets hmain hrow good I hq μ hI hword hd
    (fun u hu v hv ν hν => (hpred u hu v hv ν hν).append [rowBody pPred,body predicates.length])
  exact hc.mono_time (time_bound q T hq)

end ThreeSum.LightPairSearch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


