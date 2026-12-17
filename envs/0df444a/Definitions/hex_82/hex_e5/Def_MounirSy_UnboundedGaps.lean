-- Prove2me | Definitions.hex_82.hex_e5.Def_MounirSy_UnboundedGaps
-- name    : MounirSy_UnboundedGaps
-- status  : Definition
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:15:00.864482+00:00
-- url     : https://prove2.me/theorems/82e56d60-b1df-5ffb-bd31-fa2b318807dd
-- title:
--   Critical indices, interval witnesses and gaps for A260896
-- statement:
--   Write $(1+\sqrt 2)^{2i+1}=x_i+y_i\sqrt 2$ and $s_i=(y_i-1)/2$. At $n=s_i$ a witness consists of positive integers $m,u,v$ satisfying
--   $$2n^2<mu^2<2(n+1)^2,\qquad n^2<mv^2<(n+1)^2.$$
--   Its gap is $|u^2-2v^2|$.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/002-critical-gaps/CriticalGaps.lean#L21-L35

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/002-critical-gaps/CriticalGaps.lean


import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Prod

noncomputable section

namespace CriticalGaps

/-- The two integer coordinates of (1 + √2)^(2N+1). -/
def pell : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => (3 * (pell n).1 + 4 * (pell n).2, 2 * (pell n).1 + 3 * (pell n).2)
end CriticalGaps

namespace CriticalGaps

/-- Critical lower square-root parameter, beginning 0, 2, 14, 84, 492. -/
def s (n : ℕ) : ℤ := ((pell n).2 - 1) / 2
end CriticalGaps

namespace CriticalGaps

/-- The two strict intervals in A260896, with m, u, v all positive. -/
def Witness (n m u v : ℤ) : Prop :=
  0 < m ∧ 0 < u ∧ 0 < v ∧ 2*n^2 < m*u^2 ∧ m*u^2 < 2*(n+1)^2 ∧
  n^2 < m*v^2 ∧ m*v^2 < (n+1)^2
end CriticalGaps

namespace CriticalGaps

/-- Absolute, unnormalized gap. -/
def gap (u v : ℤ) : ℤ := |u^2 - 2*v^2|
end CriticalGaps

end


