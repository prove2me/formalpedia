-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm17_G2_chevalley_ray_unique_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:10:04.883553+00:00
-- url     : https://prove2.me/submissions/17163b18-f811-4042-8234-807914f37d1e

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_f5.hex_f1.Thm_CartanKillingClosureChevalleyRicci_pow_nonneg_int
import Theorems.hex_10.hex_33.Thm_CartanKillingClosureChevalleyRicci_pow_pos_int

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    -- Cleared derivative b^3 * P'_{G_2}(a/b) > 0 for all a >= 0, b > 0:
    let dp := 1342616 * (a ^ 3) + 424575 * (a ^ 2 * b) + 54730 * (a * b ^ 2) + 979 * (b ^ 3)
    0 < dp ∧
    (let q (u v : Int) := 335654 * u ^ 4 + 141525 * u ^ 3 * v + 27365 * u ^ 2 * v ^ 2
        + 979 * u * v ^ 3 - 387 * v ^ 4
     q 0 1 < 0 ∧ q 85171 1000000 < 0 ∧ q 85172 1000000 > 0 ∧ q 1 1 > 0) := by
  intro dp
  have ha2 : 0 ≤ a ^ 2 := pow_nonneg_int ha 2
  have ha3 : 0 ≤ a ^ 3 := pow_nonneg_int ha 3
  have hb2 : 0 < b ^ 2 := pow_pos_int hb 2
  have hb3 : 0 < b ^ 3 := pow_pos_int hb 3
  have h21 : 0 ≤ a ^ 2 * b := Int.mul_nonneg ha2 (Int.le_of_lt hb)
  have h12 : 0 ≤ a * b ^ 2 := Int.mul_nonneg ha (Int.le_of_lt hb2)
  exact ⟨by omega, by decide⟩
