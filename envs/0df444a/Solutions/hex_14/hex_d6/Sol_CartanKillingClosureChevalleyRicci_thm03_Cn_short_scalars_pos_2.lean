-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm03_Cn_short_scalars_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:19:21.941568+00:00
-- url     : https://prove2.me/submissions/8e3237da-895c-4a5e-aad1-71b2d860ef65

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    0 < 9 * n - 11 ∧ 0 < 9 * n - 5 ∧ 0 < 5 * n - 1 ∧
    4 * (n * (n + 1)) > 16 := by
  have hm : 0 ≤ n - 3 := by omega
  have h1 : n * (n + 1) = ((n - 3) + 7) * (n - 3) + 12 := by grind
  have h2 : 0 ≤ ((n - 3) + 7) * (n - 3) := Int.mul_nonneg (by omega) hm
  omega
