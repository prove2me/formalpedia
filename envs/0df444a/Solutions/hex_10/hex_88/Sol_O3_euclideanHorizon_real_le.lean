-- Prove2me | solution 1 for O3.euclideanHorizon_real_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:41.645314+00:00
-- url     : https://prove2.me/submissions/23e3b9ea-12c6-42c9-b314-bd91b74f3a2e

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {kappa : ℝ} :
    (euclideanHorizon kappa : ℝ) ≤ 2 * Real.sqrt kappa + 1 := by
  exact (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).le
end O3
