-- Prove2me | Definitions.hex_3c.hex_ad.Def_AdaptiveRefresh_Main_RAMGapSampling
-- name    : AdaptiveRefresh_Main_RAMGapSampling
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T22:06:11.967618+00:00
-- url     : https://prove2.me/theorems/3cad6b05-5e15-5984-bf8d-355450602b38
-- title:
--   Geometric skip sampling on a finite block
-- statement:
--   Decode each uniform draw into a skip length and recursively list the selected positions within the remaining block.

import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
namespace AdaptiveRefresh.Main.RAMImplementation
/-- The first successful Bernoulli trial in a block of bounded length, using
one uniform draw. The value length means that the block has no success. -/
noncomputable def geometricGap (q u : ℝ) (length : ℕ) : ℕ :=
  if h : ∃ j, j < length ∧ q ^ (j + 1) ≤ u then Nat.find h else length

/-- Positions emitted by successive geometric skips on one block. -/
noncomputable def gapSelect (q : ℝ) (ω : ℕ → ℝ) (draw offset length : ℕ) : List ℕ :=
  let k := geometricGap q (ω draw) length
  if k < length then
    (offset + k) :: gapSelect q ω (draw + 1) (offset + k + 1) (length - k - 1)
  else []
termination_by length
decreasing_by omega
end AdaptiveRefresh.Main.RAMImplementation


