-- Prove2me | solution 1 for O3.stage9InterpolationCheck_iff_actualI_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:34.446081+00:00
-- url     : https://prove2.me/submissions/b37c8cc1-0d12-4bb2-bc1a-76d1b6f9d630

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Theorems.hex_17.hex_fc.Thm_O3_stage9ActualI_eq_interpolationMargin

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution
    (cfg : OGMGExecutionConfig d) (fstar : ℝ) (hM : cfg.M ≠ 0)
    (i j : Fin (cfg.horizon + 1)) :
    (ogmgInterpolationCheck cfg i j).Holds ↔
      0 ≤ stage9ActualI cfg fstar i j := by
  rw [stage9ActualI_eq_interpolationMargin cfg fstar hM i j]
  rfl
end O3
