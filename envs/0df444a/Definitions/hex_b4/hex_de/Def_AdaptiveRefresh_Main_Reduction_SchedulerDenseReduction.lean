-- Prove2me | Definitions.hex_b4.hex_de.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseReduction
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerDenseReduction
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T00:58:36.620983+00:00
-- url     : https://prove2.me/theorems/b4de6ec6-1e02-5c07-a562-c34a3ec957d2
-- title:
--   The dense execution guarantee for the unweighted scheduler
-- statement:
--   Specify the success and resource guarantees required of the scheduler's dense branch.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_19.hex_31.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseStart
import Definitions.hex_8f.hex_32.Def_AdaptiveRefresh_Main_Reduction_ContractionEnergy

set_option autoImplicit false
open SpectralSparsify.Sampling

namespace AdaptiveRefresh.Main.Reduction

/-- Dense-branch goal with the exact-output branch already linked in. -/
noncomputable def DenseUnweightedScheduler : Prop :=
  ∀ (h : ℕ) (c : ℝ), 0 < c →
    ∃ (dense : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        0 < n → n < m → 0 < ε → ε < 1 / 2 → ValidGraph n G → G.length ≤ m →
        WeightBound 0 n G → UnweightedInput G → T ≤ (n + m + 2) ^ h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | SuccessfulOnInputs (unweightedSchedulerProgram dense) B n m 0 T ε G false S
            UnweightedInput ω}

end AdaptiveRefresh.Main.Reduction


