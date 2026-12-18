-- Prove2me | Definitions.hex_f3.hex_e1.Def_SimpleDynMech_LotteryTies
-- name    : SimpleDynMech_LotteryTies
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T22:30:17.811577+00:00
-- url     : https://prove2.me/theorems/f3e1e4f6-a7da-525c-b39e-a62eb1f63162
-- title:
--   A nondegenerate interval of lottery types
-- statement:
--   For an allocation rule admitting both partial and full service, the partial-service region contains two distinct values. For a monotone two-cut mixture this condition says that the intermediate lottery region has positive length whenever the certain purchase option is assigned. It describes the distinct thresholds in the menu construction.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, p. 18, two-step case with strictly ordered thresholds.

import Definitions.hex_b5.hex_50.Def_SimpleDynMech_CutMixture

namespace SimpleDynMech
open Set

/-- When partial service and full service both occur, the partial-service region
contains two distinct types. For a monotone two-cut mixture this excludes precisely
an isolated lottery type coexisting with the certain purchase option. -/
def HasLotteryInterval (f : ℝ → ℝ) : Prop :=
  (∃ x ∈ Icc (0:ℝ) 1, f x ∈ Ioo (0:ℝ) 1) →
  (∃ v ∈ Icc (0:ℝ) 1, f v = 1) →
  ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, x < y ∧ f x ∈ Ioo (0:ℝ) 1 ∧ f y ∈ Ioo (0:ℝ) 1

end SimpleDynMech


