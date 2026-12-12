-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm17_G2_chevalley_ray_unique_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:19:10.032268+00:00
-- url     : https://prove2.me/submissions/438893c5-f5d1-43cd-88db-5edcf6550d64

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3
theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    let dp := 1342616 * (a ^ 3) + 424575 * (a ^ 2 * b) + 54730 * (a * b ^ 2) + 979 * (b ^ 3)
    0 < dp ∧
    (let q (u v : Int) := 335654 * u ^ 4 + 141525 * u ^ 3 * v + 27365 * u ^ 2 * v ^ 2
        + 979 * u * v ^ 3 - 387 * v ^ 4
     q 0 1 < 0 ∧ q 85171 1000000 < 0 ∧ q 85172 1000000 > 0 ∧ q 1 1 > 0) := by
  intro dp
  refine ⟨?_, ?_⟩
  · have : 0 < b ^ 3 := by positivity
    have h1 : 0 ≤ a ^ 3 := by positivity
    have h2 : 0 ≤ a ^ 2 * b := by positivity
    have h3 : 0 ≤ a * b ^ 2 := by positivity
    show 0 < 1342616 * (a ^ 3) + 424575 * (a ^ 2 * b) + 54730 * (a * b ^ 2) + 979 * (b ^ 3)
    linarith
  · intro q
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [q]
