-- Prove2me | Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
-- name    : Kyprianou_Ch08_ImpulseStageRewards
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T13:42:49.222775+00:00
-- url     : https://prove2.me/theorems/6223d92a-25cb-594f-8f64-4b3d1bc3033d
-- title:
--   Nonnegative stopped reward of an individual dividend cycle
-- statement:
--   Separate the actual impulsive terminal reward by the number of paid records before ruin. The initial cycle has no earlier paid record; later cycles begin at that cycle’s actual strict record clock.
-- source:
--   Kyprianou (2006), Theorem 8.10(i), supporting cycle renewal definitions.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore

set_option autoImplicit false
open Set Kyprianou.Ch08
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- The terminal payoff paid in the unique cycle with exactly n previous
record dividends. Zero-indexed initial cycle requires no earlier record. -/
noncomputable def impulseStageReward {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (q θ x a d : ℝ) (n : ℕ) (w : Ω) : ℝ≥0∞ :=
  let T := fun m : ℕ => tauPlus X (x + (m : ℝ) * d) w
  let τ := supImpulseRuin X x a d w
  if (n = 0 ∨ T n ≤ τ) ∧ τ < T (n + 1) then
    ENNReal.ofReal (supImpulsePayoff X q θ x a d w) else 0

end Kyprianou.Ch08.StageB


