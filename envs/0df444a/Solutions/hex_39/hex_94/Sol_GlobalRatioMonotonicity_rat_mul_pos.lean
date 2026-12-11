-- Prove2me | solution 1 for GlobalRatioMonotonicity.rat_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:24.878436+00:00
-- url     : https://prove2.me/submissions/9cd56261-b8cf-4fa8-bff9-3bc8446059f0

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM
import Mathlib.Tactic

open GlobalRatioMonotonicity


theorem solution {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by exact mul_pos ha hb
