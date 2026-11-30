-- Prove2me | solution 1 for O3.condition_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:50.366124+00:00
-- url     : https://prove2.me/submissions/9836f1d4-9cd4-4ff2-b506-7bd74b2826e8

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_9a.hex_a9.Thm_O3_minimizerDistance_nonneg_of_nonempty


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p) :
    0 ≤ P.condition := by
  unfold AdmissibleInstance.condition
  exact div_nonneg
    (mul_nonneg P.L_pos.le
      (minimizerDistance_nonneg_of_nonempty P.minimizer_nonempty))
    P.eps_pos.le
end O3
