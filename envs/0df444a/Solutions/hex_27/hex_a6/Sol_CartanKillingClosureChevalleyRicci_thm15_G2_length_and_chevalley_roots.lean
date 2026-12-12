-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm15_G2_length_and_chevalley_roots
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:08:39.012422+00:00
-- url     : https://prove2.me/submissions/889e5167-a790-45ea-9b2b-bbcd73687808

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution :
    ((12243 : Int) * 12243 - 5292 * 11659 = 88191621) ∧
    (let pLen (a b : Int) := 21168 * a * a - 48972 * a * b + 11659 * b * b
     let pChevS (a b : Int) := 29635200 * a * a * a - 323969352 * a * a * b
         - 456829534 * a * b * b + 4403653469 * b * b * b
     let pChevL (a b : Int) := 4200 * a * a + 6214 * a * b - 31571 * b * b
     pLen 269459 1000000 > 0 ∧ pLen 269460 1000000 < 0 ∧
     pChevS (-3749427) 1000000 < 0 ∧ pChevS (-3749426) 1000000 > 0 ∧
     pChevL (-3579508) 1000000 > 0 ∧ pChevL (-3579507) 1000000 < 0) := by
  refine ⟨by norm_num, ?_⟩
  intro pLen pChevS pChevL
  simp only [pLen, pChevS, pChevL]
  norm_num
