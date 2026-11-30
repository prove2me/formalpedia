-- Prove2me | Definitions.hex_11.hex_6e.Def_OAIQ098E129
-- name    : OAIQ098E129
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-05T21:56:06.625239+00:00
-- url     : https://prove2.me/theorems/116e2f47-4d08-4371-8e5a-9c67c8ba23f8
-- title:
--   Definitions bundle OAIQ098E129 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2936 declarations of OpenAI's Lean: 2936 definitions. The definitions and types are `OAI.SharpPlanar.Bernstein0.N1_right.t0`, `OAI.SharpPlanar.Bernstein0.N1_right.t1`, `OAI.SharpPlanar.Bernstein0.N1_right.t10`, `OAI.SharpPlanar.Bernstein0.N1_right.t11`, `OAI.SharpPlanar.Bernstein0.N1_right.t12`, `OAI.SharpPlanar.Bernstein0.N1_right.t13`, `OAI.SharpPlanar.Bernstein0.N1_right.t14`, `OAI.SharpPlanar.Bernstein0.N1_right.t15`, `OAI.SharpPlanar.Bernstein0.N1_right.t16`, `OAI.SharpPlanar.Bernstein0.N1_right.t17`, `OAI.SharpPlanar.Bernstein0.N1_right.t18`, `OAI.SharpPlanar.Bernstein0.N1_right.t19`, `OAI.SharpPlanar.Bernstein0.N1_right.t2`, `OAI.SharpPlanar.Bernstein0.N1_right.t20`, `OAI.SharpPlanar.Bernstein0.N1_right.t21`, `OAI.SharpPlanar.Bernstein0.N1_right.t22`, `OAI.SharpPlanar.Bernstein0.N1_right.t23`, `OAI.SharpPlanar.Bernstein0.N1_right.t24`, `OAI.SharpPlanar.Bernstein0.N1_right.t25`, `OAI.SharpPlanar.Bernstein0.N1_right.t26`, `OAI.SharpPlanar.Bernstein0.N1_right.t27`, `OAI.SharpPlanar.Bernstein0.N1_right.t28`, `OAI.SharpPlanar.Bernstein0.N1_right.t3`, `OAI.SharpPlanar.Bernstein0.N1_right.t4`, `OAI.SharpPlanar.Bernstein0.N1_right.t5`, `OAI.SharpPlanar.Bernstein0.N1_right.t6`, `OAI.SharpPlanar.Bernstein0.N1_right.t7`, `OAI.SharpPlanar.Bernstein0.N1_right.t8`, `OAI.SharpPlanar.Bernstein0.N1_right.t9`, `OAI.SharpPlanar.Bernstein0.N1_right.ts`, `OAI.SharpPlanar.Bernstein1.N0_right.t0`, `OAI.SharpPlanar.Bernstein1.N0_right.t1`, `OAI.SharpPlanar.Bernstein1.N0_right.t10`, `OAI.SharpPlanar.Bernstein1.N0_right.t11`, `OAI.SharpPlanar.Bernstein1.N0_right.t12`, `OAI.SharpPlanar.Bernstein1.N0_right.t13`, `OAI.SharpPlanar.Bernstein1.N0_right.t14`, `OAI.SharpPlanar.Bernstein1.N0_right.t15`, `OAI.SharpPlanar.Bernstein1.N0_right.t16`, `OAI.SharpPlanar.Bernstein1.N0_right.t17` and 2896 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: `PlanarPacking_Certificate_AtomKernels`, `PlanarPacking_Certificate_Bernstein0`, `PlanarPacking_Certificate_Bernstein1`, `PlanarPacking_Certificate_Bernstein12`, `PlanarPacking_Certificate_Bernstein13`, `PlanarPacking_Certificate_Bernstein15`, `PlanarPacking_Certificate_Bernstein16`, `PlanarPacking_Certificate_Bernstein19`, `PlanarPacking_Certificate_Bernstein21`, `PlanarPacking_Certificate_Bernstein24`, `PlanarPacking_Certificate_Bernstein25`, `PlanarPacking_Certificate_Bernstein27`, `PlanarPacking_Certificate_Bernstein28`, `PlanarPacking_Certificate_Bernstein3`, `PlanarPacking_Certificate_Bernstein31`, `PlanarPacking_Certificate_Bernstein33`, `PlanarPacking_Certificate_Bernstein36`, `PlanarPacking_Certificate_Bernstein37`, `PlanarPacking_Certificate_Bernstein39`, `PlanarPacking_Certificate_Bernstein4`, `PlanarPacking_Certificate_Bernstein40`, `PlanarPacking_Certificate_Bernstein7`, `PlanarPacking_Certificate_Bernstein9`, `PlanarPacking_Certificate_Columns10`.
--
--   **Imports.** It imports the bundle `OAIQ098E033` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ098E240`; the statements `OAI.SharpPlanar.Bernstein0.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t14_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t15_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t16_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t17_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t19_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t20_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t21_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t22_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t23_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t24_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t25_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t26_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t27_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t28_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t14_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t15_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t17_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t18_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t19_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t20_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t21_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t22_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t23_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t24_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t25_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t27_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t28_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t14_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t16_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t17_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t18_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t19_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t20_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t21_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t22_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t23_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t24_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t27_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t28_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t14_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t16_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t17_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t18_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t19_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t20_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t21_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t22_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t23_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t24_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t27_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t28_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.ts_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.ts_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t14_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t15_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t16_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t17_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t14_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t15_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t16_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t17_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t14_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t15_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t16_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t17_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t14_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t15_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t16_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t17_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t8_contains_e` and `OAI.SharpPlanar.Bernstein9.N1_right.t9_contains_e`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_8e.hex_6a.Def_OAIQ098E033

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_AtomKernels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
noncomputable def atomKernel100_0 : Fin 7 → CBox := ![⟨⟨(-3),3⟩,⟨(-3),3⟩⟩,⟨⟨(-4),4⟩,⟨(-4),4⟩⟩,⟨⟨(-4),4⟩,⟨(-4),4⟩⟩,⟨⟨(-3),3⟩,⟨(-3),3⟩⟩,⟨⟨(-3),1⟩,⟨(-2),3⟩⟩,⟨⟨0,2⟩,⟨(-1),2⟩⟩,⟨⟨(-1490670967802415506034),(-1490670967802415341050)⟩,⟨(-7355407834301021603761),(-7355407834301021438660)⟩⟩]
noncomputable def atomKernel100_1 : Fin 7 → CBox := ![⟨⟨(-28),28⟩,⟨(-28),28⟩⟩,⟨⟨(-46),46⟩,⟨(-46),46⟩⟩,⟨⟨(-41),41⟩,⟨(-41),41⟩⟩,⟨⟨(-24),24⟩,⟨(-24),24⟩⟩,⟨⟨(-11),19⟩,⟨(-10),17⟩⟩,⟨⟨(-6),9⟩,⟨(-10),1⟩⟩,⟨⟨(-26280660926903198384712),(-26280660926903197757462)⟩,⟨6764001278873901214272,6764001278873901841058⟩⟩]
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Columns10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
noncomputable def column0_0Expr (j : Fin 6) (i k : Fin 16) : CBox := (amp0_0 j i k).mul (power0 j i k)
noncomputable def column0_0_r0_0 : Fin 16 → CBox := ![⟨⟨378311542062827993430688825,378311542062827993434397457⟩,⟨280818959643395448657707351,280818959643395448689644023⟩⟩,⟨⟨1331666599228979130210897591,1331666599228979130227801655⟩,⟨988362551579579482715436309,988362551579579482830702752⟩⟩,⟨⟨2146962531497788175833216495,2146962531497788175863401629⟩,⟨1593063641956354776640142239,1593063641956354776828125440⟩⟩,⟨⟨3049969189616626462228450039,3049969189616626462272103102⟩,⟨2262225812854807899257953502,2262225812854807899525511561⟩⟩,⟨⟨3889714875854835024013253273,3889714875854835024070022203⟩,⟨2883593774158631961166344740,2883593774158631961508274943⟩⟩,⟨⟨4778913502483939793046275845,4778913502483939793116559310⟩,⟨3540505553352508841079744403,3540505553352508841500072815⟩⟩,⟨⟨5627665378449837346635413898,5627665378449837346718987218⟩,⟨4166085584841394394714453145,4166085584841394395209796595⟩⟩,⟨⟨6510766371253528028654317922,6510766371253528028751471596⟩,⟨4815483346992079747556848999,4815483346992079748129950394⟩⟩,⟨⟨7364201298529060707722156516,7364201298529060707832690202⟩,⟨5441083017277562734612862063,5441083017277562735261153326⟩⟩,⟨⟨8243940560523596549966810136,8243940560523596550089991109⟩,⟨6084019434821486145636492800,6084019434821486146361303512⟩⟩,⟨⟨9100286616793075457456003657,9100286616793075457593089109⟩,⟨6707350587306729155093710509,6707350587306729155893998532⟩⟩,⟨⟨9977942994475396346020494176,9977942994475396346171209194⟩,⟨7343808658336446105046576812,7343808658336446105923587380⟩⟩,⟨⟨10836308992460680810680839485,10836308992460680810844505861⟩,⟨7963250310596706817095728122,7963250310596706818047274910⟩⟩,⟨⟨11712581613479463386098539267,11712581613479463386274754432⟩,⟨8592797556414290800326265139,8592797556414290801353204030⟩⟩,⟨⟨12572455852226421910154495626,12572455852226421910344883232⟩,⟨9207026715255997825398427476,9207026715255997826500452347⟩⟩,⟨⟨13447764927121316313707797874,13447764927121316313912313945⟩,⟨9829041362201440437024276438,9829041362201440438202277393⟩⟩]
noncomputable def column0_0_r0_1 : Fin 16 → CBox := ![⟨⟨14308822311873111078686857634,14308822311873111078904925050⟩,⟨10436892708345744392246456417,10436892708345744393498646171⟩⟩,⟨⟨15183434235972487698913149171,15183434235972487699144166908⟩,⟨11050659397441600063159255445,11050659397441600064485941038⟩⟩,⟨⟨16045448831436297202682759275,16045448831436297202926237549⟩,⟨11651063188190215523986643800,11651063188190215525386203018⟩⟩,⟨⟨16919535355801448301074391929,16919535355801448301334319766⟩,⟨12255819690029389626741591744,12255819690029389628217514672⟩⟩,⟨⟨17782335736979317989927100379,17782335736979317990198496056⟩,⟨12847771376303458639048444236,12847771376303458640595922897⟩⟩,⟨⟨18656004585714032501125315467,18656004585714032501408367766⟩,⟨13442734050447643211342716015,13442734050447643212962365938⟩⟩,⟨⟨19519448836556444547035768529,19519448836556444547335547500⟩,⟨14025278416402922418350761055,14025278416402922420045087277⟩⟩,⟨⟨20392760588543402486738556135,20392760588543402487049144778⟩,⟨14609657408285129582514561527,14609657408285129584279674927⟩⟩,⟨⟨21256721204025116439833208668,21256721204025116440159654945⟩,⟨15181879993059881249450777811,15181879993059881251289188999⟩⟩,⟨⟨22129699016728950112682772901,22129699016728950113026128145⟩,⟨15754889044419873612481774019,15754889044419873614394488742⟩⟩,⟨⟨22994053180899398037616537760,22994053180899398037969404769⟩,⟨16315911478453393615071932916,16315911478453393617052608712⟩⟩,⟨⟨23866688543885904278088930043,23866688543885904278458038123⟩,⟨16876774711011986281539721682,16876774711011986283593318720⟩⟩,⟨⟨24731311510389197931172609394,24731311510389197931548898887⟩,⟨17425752272733752565617488840,17425752272733752567736553660⟩⟩,⟨⟨25603567686077201656160832709,25603567686077201656556058896⟩,⟨17973709169137016177459783530,17973709169137016179652706487⟩⟩,⟨⟨26468328045561050646134816628,26468328045561050646544837308⟩,⟨18509829653360925939424497841,18509829653360925941687312662⟩⟩,⟨⟨27340142110550102090222557350,27340142110550102090649117184⟩,⟨19044138907209704660497971245,19044138907209704662831921059⟩⟩]
noncomputable def column0_0_r0_2 : Fin 16 → CBox := ![⟨⟨28204898260586856221040224542,28204898260586856221472436376⟩,⟨19566622291115746823395139553,19566622291115746825791624206⟩⟩,⟨⟨29076182276017907754051154799,29076182276017907754501407854⟩,⟨20086564912406391954881087014,20086564912406391957348681137⟩⟩,⟨⟨29940779691262844416908054211,29940779691262844417374463124⟩,⟨20594663514638012992199997309,20594663514638012994736354523⟩⟩,⟨⟨30811421321048063678279175682,30811421321048063678763027497⟩,⟨21099545421570495252051229556,21099545421570495254657125800⟩⟩,⟨⟨31675690378430352253614927193,31675690378430352254118177316⟩,⟨21592544366820899012975086290,21592544366820899015650811183⟩⟩,⟨⟨32545553154869964859143803385,32545553154869964859647902246⟩,⟨22081698606609540010238897349,22081698606609540012971682807⟩⟩,⟨⟨33409307359673668454705931423,33409307359673668455226772126⟩,⟨22558916475928545985105558832,22558916475928545987905201731⟩⟩,⟨⟨34278230725412291629380855406,34278230725412291629916010275⟩,⟨23031705165133992404320309024,23031705165133992407184960653⟩⟩,⟨⟨35141265238770782233887808782,35141265238770782234439826335⟩,⟨23492494753040581282218623758,23492494753040581285148966175⟩⟩,⟨⟨36009064450886533007781582273,36009064450886533008351144693⟩,⟨23948310796182392936841348272,23948310796182392939837567903⟩⟩,⟨⟨36871154853038013024675934706,36871154853038013025262904945⟩,⟨24392059921062462114720685405,24392059921062462117781646217⟩⟩,⟨⟨37737620807858560762393564022,37737620807858560762976454036⟩,⟨24830328546372219500602684874,24830328546372219503713930651⟩⟩,⟨⟨38598522052996473288517933757,38598522052996473289121886964⟩,⟨25256460876888086316807525274,25256460876888086319984616559⟩⟩,⟨⟨39463421072625266671623914143,39463421072625266672245569840⟩,⟨25676641015292465000447350579,25676641015292465003687714230⟩⟩,⟨⟨40322866605140757566123963765,40322866605140757566766225691⟩,⟨26084616886204301238602945601,26084616886204301241907407400⟩⟩,⟨⟨41185940214987332205277881576,41185940214987332205933160420⟩,⟨26486202411263563020390396553,26486202411263563023753650678⟩⟩]
noncomputable def column0_0_r0_3 : Fin 16 → CBox := ![⟨⟨42043641226155268002392648332,42043641226155268003065794520⟩,⟨26875519609251160951742022670,26875519609251160955166147981⟩⟩,⟨⟨42904605944822856761823993661,42904605944822856762515987405⟩,⟨27258040450207141513625997314,27258040450207141517111174555⟩⟩,⟨⟨43760250755218848583754502396,43760250755218848584466058581⟩,⟨27628234955237454796424907591,27628234955237454799970517487⟩⟩,⟨⟨44618797912588186054663784207,44618797912588186055357460075⟩,⟨27991258091564023351005517757,27991258091564023354587578616⟩⟩,⟨⟨45472051469783390772308783444,45472051469783390773024767927⟩,⟨28341904762848345332271418520,28341904762848345335914201166⟩⟩,⟨⟨46327847065219614779673637224,46327847065219614780408643976⟩,⟨28685035106133977553842457415,28685035106133977557543380554⟩⟩,⟨⟨47178350549239536336495346944,47178350549239536337249026231⟩,⟨29015748304245134030180141551,29015748304245134033937909526⟩⟩,⟨⟨48031035159014761746081528642,48031035159014761746852248315⟩,⟨29338629471481362460335520807,29338629471481362464148587298⟩⟩,⟨⟨48878405690090595141535607400,48878405690090595142325647516⟩,⟨29649063610068885735413664321,29649063610068885739282342407⟩⟩,⟨⟨49727594431017382780815346187,49727594431017382781615397326⟩,⟨29951378591216227304150521747,29951378591216227308068621045⟩⟩,⟨⟨50571424875580975783382489078,50571424875580975784201619648⟩,⟨30241228613171176483341832023,30241228613171176487313763197⟩⟩,⟨⟨51416707430266351707627924701,51416707430266351708462292397⟩,⟨30522700335057660488297952507,30522700335057660492320824723⟩⟩,⟨⟨52256566302127791384157556113,52256566302127791385008890708⟩,⟨30791702109075164743222931648,30791702109075164747296701956⟩⟩,⟨⟨53097507010032401755134589885,53097507010032401756002509515⟩,⟨31052093897138619170812420917,31052093897138619174936250574⟩⟩,⟨⟨53932938464358250329050156493,53932938464358250329935526537⟩,⟨31300024531497769248276607812,31300024531497769252449923167⟩⟩,⟨⟨54769076481877509093063068010,54769076481877509093965378207⟩,⟨31539140470534109143746569204,31539140470534109147968431628⟩⟩]
noncomputable def column0_0_r0_4 : Fin 16 → CBox := ![⟨⟨55599600400044430279596489633,55599600400044430280456632785⟩,⟨31765818541624915217593638770,31765818541624915221829193764⟩⟩,⟨⟨56430449932046836989392908483,56430449932046836990279579119⟩,⟨31983503736496996977353924506,31983503736496996981641985495⟩⟩,⟨⟨57255562095740320694089553746,57255562095740320695000482168⟩,⟨32188789430216819427944000471,32188789430216819432282120505⟩⟩,⟨⟨58080612700352613174711325380,58080612700352613175644185321⟩,⟨32384930167374050207444275863,32384930167374050211830409703⟩⟩,⟨⟨58899785053456634287209128171,58899785053456634288163208010⟩,⟨32568725332022144157566479144,32568725332022144161999098508⟩⟩,⟨⟨59718502021340807282109275788,59718502021340807283086640234⟩,⟨32743249142652864305519028991,32743249142652864309998529253⟩⟩,⟨⟨60531183018252352425183986271,60531183018252352426178685880⟩,⟨32905497252393420829650359909,32905497252393420834172359693⟩⟩,⟨⟨61343007827150606228860883385,61343007827150606229877004345⟩,⟨33058372878060483774607458770,33058372878060483779173439925⟩⟩,⟨⟨62148622866175471732993758074,62148622866175471734032478056⟩,⟨33199058906417518824755352795,33199058906417518829364808638⟩⟩,⟨⟨62952973711087682697120138470,62952973711087682698163325364⟩,⟨33330296168098077477786605860,33330296168098077482429155116⟩⟩,⟨⟨63750925651547277112551372332,63750925651547277113618222993⟩,⟨33449446371301043488697933130,33449446371301043493382676848⟩⟩,⟨⟨64547198050538409955757745431,64547198050538409956844854451⟩,⟨33559095942853610773244644570,33559095942853610777969002653⟩⟩,⟨⟨65336867812153771335287373530,65336867812153771336396725978⟩,⟨33656777553178897444358582383,33656777553178897449122450996⟩⟩,⟨⟨66124435287456141003171750407,66124435287456141004296306269⟩,⟨33744930640386218782541189321,33744930640386218787340171569⟩⟩,⟨⟨66905182530484269066554498451,66905182530484269067701630570⟩,⟨33821251469942742889923228753,33821251469942742894759978541⟩⟩,⟨⟨67683397364254630713157974755,67683397364254630714323274317⟩,⟨33888039396421746758640197394,33888039396421746763511684498⟩⟩]
noncomputable def column0_0_r0_5 : Fin 16 → CBox := ![⟨⟨68454561248740610753682223460,68454561248740610754867729884⟩,⟨33943147352112959452511102406,33943147352112959457417229970⟩⟩,⟨⟨69222755312549499249678731997,69222755312549499250884213562⟩,⟨33988741053538277635043324134,33988741053538277639983176081⟩⟩,⟨⟨69983655334931225535412067878,69983655334931225536639444594⟩,⟨34022823564201310977360324779,34022823564201310982333717437⟩⟩,⟨⟨70741140991797938939394144737,70741140991797938940642733996⟩,⟨34047432992452848340755956017,34047432992452848345761727092⟩⟩,⟨⟨71491077896962809045276583913,71491077896962809046547086011⟩,⟨34060716349430478757259584231,34060716349430478762296932961⟩⟩,⟨⟨72237148974501104277606170243,72237148974501104278772623100⟩,⟨34064589788445292320981030046,34064589788445292325989723380⟩⟩,⟨⟨72975405741249243426677587221,72975405741249243427872519602⟩,⟨34057338401089569234851897418,34057338401089569239893881070⟩⟩,⟨⟨73709338574254111153858595339,73709338574254111155078681792⟩,⟨34040761696371490594698940881,34040761696371490599771769546⟩⟩,⟨⟨74435181471973219696829608534,74435181471973219698072632230⟩,⟨34013277264210434426079473895,34013277264210434431180963425⟩⟩,⟨⟨75156236012556517648894909829,75156236012556517650160454226⟩,⟨33976572968125476016651537086,33976572968125476021780650052⟩⟩,⟨⟨75868915726761529186672883607,75868915726761529187957737027⟩,⟨33929193571647001170631834161,33929193571647001175786002704⟩⟩,⟨⟨76576336719932691822346499543,76576336719932691823649948635⟩,⟨33872720006806996585805953076,33872720006806996590984034533⟩⟩,⟨⟨77275089544170907711176407328,77275089544170907712502705049⟩,⟨33805819119027701456513582375,33805819119027701461716337042⟩⟩,⟨⟨77968107766557648954671650666,77968107766557648956014205854⟩,⟨33729969362237472569331976994,33729969362237472574555700770⟩⟩,⟨⟨78652156858028397931898229276,78652156858028397933260945208⟩,⟨33643954783428495738555404099,33643954783428495743800703836⟩⟩,⟨⟨79329990417240758869727769888,79329990417240758871111803575⟩,⟨33549155572841946465039061201,33549155572841946470305588904⟩⟩]
noncomputable def column0_0_r0_6 : Fin 16 → CBox := ![⟨⟨79998547113329202162620917337,79998547113329202164012247017⟩,⟨33444468290979898864827480874,33444468290979898870108250763⟩⟩,⟨⟨80660402805288127033634284472,80660402805288127035049521322⟩,⟨33331178859276799385126875153,33331178859276799390428055621⟩⟩,⟨⟨81312667998066685698607006669,81312667998066685700037353347⟩,⟨33208291838974914275371920264,33208291838974914280688791191⟩⟩,⟨⟨81957742719445335929154776602,81957742719445335930608640189⟩,⟨33077002675531881644904503464,33077002675531881650239671945⟩⟩,⟨⟨82592908285054304001344565134,82592908285054304002816974566⟩,⟨32936419578384960680792644590,32936419578384960686142995161⟩⟩,⟨⟨83220390497816444449627148836,83220390497816444451120614705⟩,⟨32787651123570488537913784401,32787651123570488543279505200⟩⟩,⟨⟨83837640777498492328767881131,83837640777498492330236789461⟩,⟨32629904963016883350875974823,32629904963016883356238224457⟩⟩,⟨⟨84446712022363487013130798019,84446712022363487014624468843⟩,⟨32464206237890538533488414364,32464206237890538538865752372⟩⟩,⟨⟨85045225351795677437490159990,85045225351795677439003888455⟩,⟨32289857971855168716594406353,32289857971855168721983906253⟩⟩,⟨⟨85635061807313951479219174215,85635061807313951480750403638⟩,⟨32107805146694643151844844671,32107805146694643157244748167⟩⟩,⟨⟨86214012090756224588174849418,86214012090756224589726126899⟩,⟨31917442211428757987634565651,31917442211428757993044773521⟩⟩,⟨⟨86783786174542563212201494211,86783786174542563213767466703⟩,⟨31719637116644790279297073013,31719637116644790284714813114⟩⟩,⟨⟨87342344500203965546376282936,87342344500203965547959393023⟩,⟨31513871905320657643131487400,31513871905320657648556610884⟩⟩,⟨⟨87891226508748835868769632856,87891226508748835870373022195⟩,⟨31300940488448425337160912281,31300940488448425342593777345⟩⟩,⟨⟨88428562801662577380483245677,88428562801662577382084107826⟩,⟨31080408778200190330966056523,31080408778200190336397592926⟩⟩,⟨⟨88955722585023898047184466234,88955722585023898048802950078⟩,⟨30852999510776174648816819497,30852999510776174654253424329⟩⟩]
noncomputable def column0_0_r0_7 : Fin 16 → CBox := ![⟨⟨89471007293620074307810677720,89471007293620074309443933417⟩,⟨30618358842001581721573877913,30618358842001581727013521497⟩⟩,⟨⟨89975615961189654862530761412,89975615961189654864181566675⟩,⟨30377141080246719419684262068,30377141080246719425127169766⟩⟩,⟨⟨90468021773660573981235773166,90468021773660573982891446607⟩,⟨30129069092098045360784377827,30129069092098045366225311931⟩⟩,⟨⟨90949253427100935871843847663,90949253427100935873514325468⟩,⟨29874731395430845528018937522,29874731395430845533460517286⟩⟩,⟨⟨91417957013568803474833549159,91417957013568803476510882515⟩,⟨29613924121527062974308344712,29613924121527062979746985194⟩⟩,⟨⟨91874990502927410905285324762,91874990502927410906977927820⟩,⟨29347172533023955868096515070,29347172533023955873534277918⟩⟩,⟨⟨92319174279347974813818738906,92319174279347974815520235899⟩,⟨29074342661509663607442172222,29074342661509663612876071063⟩⟩,⟨⟨92751194978277172134517374702,92751194978277172136227833982⟩,⟨28795898954513875379776267720,28795898954513875385205661197⟩⟩,⟨⟨93170048887946097646631548034,93170048887946097648351022607⟩,⟨28511774056673731132603971601,28511774056673731138027921077⟩⟩,⟨⟨93576250483888385773688812475,93576250483888385775418524332⟩,⟨28222373951828187648550883000,28222373951828187653969143556⟩⟩,⟨⟨93968973792359875157989034458,93968973792359875159725569197⟩,⟨27927694683538314643623659589,27927694683538314649034298201⟩⟩,⟨⟨94348560087499663882190541655,94348560087499663883934663776⟩,⟨27628086040582247213596903024,27628086040582247218999520129⟩⟩,⟨⟨94714363186679370151508024400,94714363186679370153256465559⟩,⟨27323604320942228393626537092,27323604320942228399019265710⟩⟩,⟨⟨95066549905414100952799530219,95066549905414100954551388242⟩,⟨27014545309665093313693105191,27014545309665093319075134389⟩⟩,⟨⟨95404656122550905998424816123,95404656122550906000177246728⟩,⟨26701022481205605924545629791,26701022481205605929915319235⟩⟩,⟨⟨95728672721196517279186313519,95728672721196517280935896815⟩,⟨26383279735995478162471650861,26383279735995478167827510336⟩⟩]
noncomputable def column0_0_r0_8 : Fin 16 → CBox := ![⟨⟨96038320128470408682068971885,96038320128470408683825627402⟩,⟨26061484710897266570438870431,26061484710897266575782752868⟩⟩,⟨⟨96333411602888557765900804993,96333411602888557767675046831⟩,⟨25735831473353895756343611802,25735831473353895761677788714⟩⟩,⟨⟨96613854823274779851720659088,96613854823274779853508781229⟩,⟨25406538870143562773074529561,25406538870143562778397077653⟩⟩,⟨⟨96879283510092067015075575088,96879283510092067016875105056⟩,⟨25073753124248686427113741522,25073753124248686432423385410⟩⟩,⟨⟨97129795515175046070067854734,97129795515175046071877434394⟩,⟨24737741399455656692429239499,24737741399455656697724699126⟩⟩,⟨⟨97364842882257704880083396055,97364842882257704881900130165⟩,⟨24398604003804880042800071543,24398604003804880048080076970⟩⟩,⟨⟨97584716777672036418018038405,97584716777672036419842338956⟩,⟨24056653583071829665580732130,24056653583071829670844540426⟩⟩,⟨⟨97788685199523136198329241955,97788685199523136200157868995⟩,⟨23711946404673360898115636842,23711946404673360903361905898⟩⟩,⟨⟨97977235993713229902425052518,97977235993713229904258727175⟩,⟨23364837817809415750288238356,23364837817809415755516261913⟩⟩,⟨⟨98149450507473328229586139009,98149450507473328231425363846⟩,⟨23015341871945175862205809638,23015341871945175867415246925⟩⟩,⟨⟨98306016859488166684744778620,98306016859488166686589203357⟩,⟨22663853896397280871731705560,22663853896397280876921661008⟩⟩,⟨⟨98445826897244472657423417441,98445826897244472659266478389⟩,⟨22310347497021402254751579345,22310347497021402259920054611⟩⟩,⟨⟨98569772839319364473440794305,98569772839319364475290978304⟩,⟨21955255314214504301162199798,21955255314214504306310276060⟩⟩,⟨⟨98676553932462718222644921692,98676553932462718224493993438⟩,⟨21598512239333033173831772514,21598512239333033178957191224⟩⟩,⟨⟨98767270563185905651422500775,98767270563185905653280842644⟩,⟨21240585608294173820440640889,21240585608294173825544888237⟩⟩,⟨⟨98840426014599106789809813349,98840426014599106791663759429⟩,⟨20881373284727967358959779292,20881373284727967364039453461⟩⟩]
noncomputable def column0_0_r0_9 : Fin 16 → CBox := ![⟨⟨98897333158517595057090896926,98897333158517595058942811558⟩,⟨20521374737363146309806282733,20521374737363146314861077759⟩⟩,⟨⟨98936295678432651043101658185,98936295678432651044948698708⟩,⟨20160452449243601362522908740,20160452449243601367551911480⟩⟩,⟨⟨98958843508018617606173104419,98958843508018617608037371252⟩,⟨19799135511579469413225469068,19799135511579469418232398602⟩⟩,⟨⟨98963076809444127018199745586,98963076809444127020055831092⟩,⟨19437252636863958055812962623,19437252636863958060792283708⟩⟩,⟨⟨98950747425420686208614516907,98950747425420686210465253859⟩,⟨19075360080499176050502396461,19075360080499176055453916943⟩⟩,⟨⟨98919747775113580444137262947,98919747775113580445985712956⟩,⟨18713254359720041978644876886,18713254359720041983568876650⟩⟩,⟨⟨98872056741226453902939850054,98872056741226453904779268266⟩,⟨18351516487653670746215804907,18351516487653670751110326999⟩⟩,⟨⟨98805354462264414166599777431,98805354462264414168433214921⟩,⟨17989912329031533152543390293,17989912329031533157408661403⟩⟩,⟨⟨98721852290684114163515870886,98721852290684114165339575443⟩,⟨17629045299948293362883940737,17629045299948293367718526253⟩⟩,⟨⟨98619013212785837645955933017,98619013212785837647764600143⟩,⟨17268652124907410023478112121,17268652124907410028280863886⟩⟩,⟨⟨98499286796433229677422563007,98499286796433229679273837166⟩,⟨16909356319902288730801788940,16909356319902288735582002487⟩⟩,⟨⟨98359913650272973194591800585,98359913650272973196432082752⟩,⟨16550866952923070452781569245,16550866952923070457529567337⟩⟩,⟨⟨98203587638479469102478860879,98203587638479469104310354613⟩,⟨16193825388540794257788327040,16193825388540794262503774762⟩⟩,⟨⟨98027321390349533912971444605,98027321390349533914788359595⟩,⟨15837914495172485311863216161,15837914495172485316544961161⟩⟩,⟨⟨97834059504391608457756838561,97834059504391608459568640817⟩,⟨15483791286521092673150734586,15483791286521092677799687930⟩⟩,⟨⟨97620580627681174498107489003,97620580627681174499903566843⟩,⟨15131113863256406166234031472,15131113863256406170848238788⟩⟩]
noncomputable def column0_0_r0_10 : Fin 16 → CBox := ![⟨⟨97390086912867344350276195086,97390086912867344352076033281⟩,⟨14780552740828819564628757785,14780552740828819569210489084⟩⟩,⟨⟨97139116592947780557212736810,97139116592947780558999409213⟩,⟨14431742660412235113254431996,14431742660412235117800932220⟩⟩,⟨⟨96871136604084608377349144251,96871136604084608379123372866⟩,⟨14085365544115665067314126000,14085365544115665071824920811⟩⟩,⟨⟨96582437873319470368819799000,96582437873319470370586490577⟩,⟨13741034159718472474575369687,13741034159718472479050915172⟩⟩,⟨⟨96276759790541569261825832662,96276759790541569263575929424⟩,⟨13399439793469008081012805458,13399439793469008085451144826⟩⟩,⟨⟨95950138590273254141891629098,95950138590273254143630610788⟩,⟨13060174605017349705162481040,13060174605017349709564243475⟩⟩,⟨⟨95606594262390733484756258978,95606594262390733486482528441⟩,⟨12723937255106552652234238777,12723937255106552656598638096⟩⟩,⟨⟨95241900428894401739103182556,95241900428894401740812650644⟩,⟨12390300640894033490724794980,12390300640894033495051076666⟩⟩,⟨⟨94860366341589850359573188914,94860366341589850361264406725⟩,⟨12059968861176121737131284003,12059968861176121741418610749⟩⟩,⟨⟨94457494513127834908259498846,94457494513127834909929712416⟩,⟨11732496877730393754033078244,11732496877730393758281049109⟩⟩,⟨⟨94037892679524014081614329130,94037892679524014083258410785⟩,⟨11408592344513062947908348434,11408592344513062952115845349⟩⟩,⟨⟨93596783121779459642338349168,93596783121779459644129670995⟩,⟨11087793597516540845287794195,11087793597516540849475224794⟩⟩,⟨⟨93139081893098735486275151796,93139081893098735488048855202⟩,⟨10770810016866029135305634606,10770810016866029139452396747⟩⟩,⟨⟨92659721240414412433476265140,92659721240414412435233354915⟩,⟨10457164605754967822352841454,10457164605754967826458982298⟩⟩,⟨⟨92163936034662120541360157310,92163936034662120543098975003⟩,⟨10147566695747042483571559275,10147566695747042487636400828⟩⟩,⟨⟨91646357944657780216571631681,91646357944657780218294689364⟩,⟨9841525234431027346778192389,9841525234431027350801846139⟩⟩]
noncomputable def column0_0_r0_11 : Fin 16 → CBox := ![⟨⟨91112551891484927867706724524,91112551891484927869412804422⟩,⟨9539747784694594551684359779,9539747784694594555666066034⟩⟩,⟨⟨90556837610772477109466595138,90556837610772477111158586629⟩,⟨9241730500650504852354936742,9241730500650504856294974073⟩⟩,⟨⟨89985122110909477398115349059,89985122110909477399786542087⟩,⟨8948177511359966319749472818,8948177511359966323646688825⟩⟩,⟨⟨89391400949767563554521896610,89391400949767563556182291287⟩,⟨8658573425161124298861227095,8658573425161124302716454661⟩⟩,⟨⟨88781936147671460061573034442,88781936147671460063212150503⟩,⟨8373617327437889149261623485,8373617327437889153073274967⟩⟩,⟨⟨88150385861677238790378049944,88150385861677238791998670254⟩,⟨8092783514580870336734144823,8092783514580870340502456471⟩⟩,⟨⟨87503381030302004590924749110,87503381030302004592521397367⟩,⟨7816764474064052210196796286,7816764474064052213920842333⟩⟩,⟨⟨86834228107044795690566264991,86834228107044795692165643205⟩,⟨7545025410752985480427589493,7545025410752985484109575863⟩⟩,⟨⟨86149941943930302384149631883,86149941943930302385725594913⟩,⟨7278250715894759869913026740,7278250715894759873550072616⟩⟩,⟨⟨85443461793045652414065212446,85443461793045652415619476618⟩,⟨7015897710236379092422004661,7015897710236379096014283542⟩⟩,⟨⟨84722202627229175139732967734,84722202627229175141270572986⟩,⟨6758641246669239888520605279,6758641246669239892068126490⟩⟩,⟨⟨83978719672087676251858128560,83978719672087676253370546706⟩,⟨6505931956521962205391399288,6505931956521962208893356421⟩⟩,⟨⟨83220845581676824493155966098,83220845581676824494645245891⟩,⟨6258433768633704357824861519,6258433768633704361280929626⟩⟩,⟨⟨82440733251133709762982431376,82440733251133709764447570653⟩,⟨6015591807141111062193489425,6015591807141111065603596898⟩⟩,⟨⟨81646652091747448070933348693,81646652091747448072370224976⟩,⟨5778057747779290293595655983,5778057747779290296959159454⟩⟩,⟨⟨80830332710398563826900101242,80830332710398563828305258324⟩,⟨5545272377403089911637629214,5545272377403089914954196249⟩⟩]
noncomputable def column0_0_r0_12 : Fin 16 → CBox := ![⟨⟨80000502055091529490123526957,80000502055091529491596314820⟩,⟨5317873846414489121261198724,5317873846414489124536965365⟩⟩,⟨⟨79148446630478481508131449333,79148446630478481509586052894⟩,⟨5095299762064869340484686412,5095299762064869343713793100⟩⟩,⟨⟨78283373622223876847967369462,78283373622223876849402358015⟩,⟨4878173534157658307021174060,4878173534157658310203191437⟩⟩,⟨⟨77396101527372456284348535043,77396101527372456285765112056⟩,⟨4665930735800409119982889215,4665930735800409123117755145⟩⟩,⟨⟨76496342645704898941408768483,76496342645704898942805570826⟩,⟨4459178877997746728919889536,4459178877997746732007083636⟩⟩,⟨⟨75574421195248408632044040037,75574421195248408633423703960⟩,⟨4257352632898190135347403560,4257352632898190138387058571⟩⟩,⟨⟨74640581939279942146709028286,74640581939279942148065145285⟩,⟨4061042511632516489307701700,4061042511632516492299164131⟩⟩,⟨⟨73684625857188758862289807357,73684625857188758863635936218⟩,⟨3869683406176638908315998746,3869683406176638911259852707⟩⟩,⟨⟨72717360347935638420236403166,72717360347935638421557721364⟩,⟨3683847783854369402533120466,3683847783854369405428147995⟩⟩,⟨⟨71728031124513723025901056977,71728031124513723027201076159⟩,⟨3502971864668152943746851418,3502971864668152946593253176⟩⟩,⟨⟨70728041630345612353238674551,70728041630345612354514257732⟩,⟨3327609085315448674140741267,3327609085315448676938124086⟩⟩,⟨⟨69706046765619109355573657502,69706046765619109356824151894⟩,⟨3157198089184767472311414447,3157198089184767475059609758⟩⟩,⟨⟨68674083155717387051473281206,68674083155717387052692846697⟩,⟨2992272352567045737578527473,2992272352567045740276950460⟩⟩,⟨⟨67620175285568061753780518015,67620175285568061755031217350⟩,⟨2832274024443162824423719330,2832274024443162827074965393⟩⟩,⟨⟨66557034417628224688557757480,66557034417628224689781308803⟩,⟨2677715747834554773920167371,2677715747834554776521519967⟩⟩,⟨⟨65472010317928385324973030721,65472010317928385326170410419⟩,⟨2528044245994749679767516052,2528044245994749682318864181⟩⟩]
noncomputable def column0_0_r0_13 : Fin 16 → CBox := ![⟨⟨64378535368065489524248171022,64378535368065489525420116960⟩,⟨2383750512559332013143702897,2383750512559332015644754825⟩⟩,⟨⟨63263234830527651836873102096,63263234830527651838027273052⟩,⟨2244286899779031620255011252,2244286899779031622706037891⟩⟩,⟨⟨62140314575590477618887176169,62140314575590477620011076854⟩,⟨2110121992313872811145872227,2110121992313872813546295078⟩⟩,⟨⟨60995619146876161668795981245,60995619146876161669894046707⟩,⟨1980714811696364918366012008,1980714811696364920715808720⟩⟩,⟨⟨59844187212359458890024580831,59844187212359458891090783581⟩,⟨1856510830277743880984716839,1856510830277743883283482398⟩⟩,⟨⟨58671018784936478611624800568,58671018784936478612699109809⟩,⟨1736976764180635341971203044,1736976764180635344220060883⟩⟩,⟨⟨57492052875717392047115812747,57492052875717392048163592447⟩,⟨1622534326049713407210348197,1622534326049713409408155314⟩⟩,⟨⟨56291372114626450545302811306,56291372114626450546323718946⟩,⟨1512658936344256479336264933,1512658936344256481482801657⟩⟩,⟨⟨55085893251315210129462843121,55085893251315210130457287955⟩,⟨1407747956167503323980338131,1407747956167503326075432793⟩⟩,⟨⟨53858697834819218658392192670,53858697834819218659364313023⟩,⟨1307286503868251436893393964,1307286503868251438937065631⟩⟩,⟨⟨52627769626328846110318238101,52627769626328846111263620753⟩,⟨1211647052311521194711346766,1211647052311521196703480775⟩⟩,⟨⟨51375092269471411817834776926,51375092269471411818779080078⟩,⟨1120325394419977580946962420,1120325394419977582887866131⟩⟩,⟨⟨50119820263601198825673833870,50119820263601198826586439452⟩,⟨1033668632783766789029662649,1033668632783766790918570963⟩⟩,⟨⟨48842726480580325910958142916,48842726480580325911842203465⟩,⟨951184194001238312573533747,951184194001238314410353179⟩⟩,⟨⟨47564257650757907183994369916,47564257650757907184851517976⟩,⟨873193382478778129266985523,873193382478778131051824403⟩⟩,⟨⟨46263843192459105094237101481,46263843192459105095064128514⟩,⟨799216199261019384376208436,799216199261019386108707476⟩⟩]
noncomputable def column0_0_r0_14 : Fin 16 → CBox := ![⟨⟨44963365643193229008547209192,44963365643193229009363900444⟩,⟨729547776200882343574877828,729547776200882345255341261⟩⟩,⟨⟨43640753516496572730994291626,43640753516496572731782810261⟩,⟨663721610450788541166099018,663721610450788542794030911⟩⟩,⟨⟨42319496527379578949875403835,42319496527379578950638220084⟩,⟨602006339832014249171260384,602006339832014250746861768⟩⟩,⟨⟨40975833456671023115907269591,40975833456671023116637414032⟩,⟨543949859357081181646498795,543949859357081183169304816⟩⟩,⟨⟨39635068043190852236975408004,39635068043190852237691907815⟩,⟨489794043517787819130304230,489794043517787820600681353⟩⟩,⟨⟨38271520160944685274903817786,38271520160944685275591637752⟩,⟨439102066216815581084101517,439102066216815582501539531⟩⟩,⟨⟨36912560424497651083511352883,36912560424497651084181362749⟩,⟨392088820717132348098431522,392088820717132349463318108⟩⟩,⟨⟨35530307857230846713844512723,35530307857230846714484277120⟩,⟨348333619306281088130976886,348333619306281089442719959⟩⟩,⟨⟨34154513553232396885049512305,34154513553232396885660357091⟩,⟨308024206653351163175461003,308024206653351164434300276⟩⟩,⟨⟨32754743364966791659453834760,32754743364966791660044225003⟩,⟨270756870595871614279114917,270756870595871615484728568⟩⟩,⟨⟨31363524387602547695831624896,31363524387602547696391354191⟩,⟨236692089412541807792396842,236692089412541808945099126⟩⟩,⟨⟨29947420983976246643248026662,29947420983976246643785512498⟩,⟨205443940580299416306709924,205443940580299417405994689⟩⟩,⟨⟨28542244950103857905565917281,28542244950103857906081174196⟩,⟨177145566659373585826136067,177145566659373586872404914⟩⟩,⟨⟨27110976386795096436684723387,27110976386795096437169315218⟩,⟨151429625129291871077879168,151429625129291872070513408⟩⟩,⟨⟨25693381412495025249036712935,25693381412495025249497163567⟩,⟨128401900680338309851939701,128401900680338310791549660⟩⟩,⟨⟨24248078776185217400427539396,24248078776185217400862917835⟩,⟨107714396958163729381202407,107714396958163730267050860⟩⟩]
noncomputable def column0_0_r0_15 : Fin 16 → CBox := ![⟨⟨22819695353392487777180970236,22819695353392487777590002934⟩,⟨89445564220051466975057184,89445564220051467807737801⟩⟩,⟨⟨21361419760645051439078504827,21361419760645051439460186668⟩,⟨73267494093875803124120946,73267494093875803902879203⟩⟩,⟨⟨19924009505566803118013104315,19924009505566803118367220001⟩,⟨59231369344202456936556168,59231369344202457662211626⟩⟩,⟨⟨18453695453727093463806778261,18453695453727093464135974941⟩,⟨47030087516273334130242158,47030087516273334801823534⟩⟩,⟨⟨17009223442553061767317147552,17009223442553061767620600429⟩,⟨36687671334739435305077397,36687671334739435923527200⟩⟩,⟨⟨15527573120279843514137754873,15527573120279843514414233558⟩,⟨27918520002247788793583632,27918520002247789357785564⟩⟩,⟨⟨14078353508990555872071829531,14078353508990555872320812923⟩,⟨20719639371979333188875078,20719639371979333700051968⟩⟩,⟨⟨12585618000455526853329608154,12585618000455526853553106121⟩,⟨14827608142347008284844809,14827608142347008741575161⟩⟩,⟨⟨11134640317483545321410296670,11134640317483545321607020696⟩,⟨10212585393443974171467746,10212585393443974575261628⟩⟩,⟨⟨9630099532377512377933085041,9630099532377512378102576425⟩,⟨6633999710382994776162343,6633999710382995125247423⟩⟩,⟨⟨8181883550284142958286774049,8181883550284142958429600246⟩,⟨4035341697483126378993632,4035341697483126675442683⟩⟩,⟨⟨6662337732184249128497174259,6662337732184249128612745255⟩,⟨2199579725058594788103673,2199579725058595029423765⟩⟩,⟨⟨5225792715938785250197728549,5225792715938785250286884195⟩,⟨1043675318613417551057325,1043675318613417740262698⟩⟩,⟨⟨3679527966689603314330843893,3679527966689603314392694236⟩,⟨374922150676004235574085,374922150676004368771687⟩⟩,⟨⟨2282638338302584531647945235,2282638338302584531683192216⟩,⟨83730397008744458447737,83730397008744541060019⟩⟩,⟨⟨648527168554654566893053535,648527168554654566901193333⟩,⟨2643193656450817007879,2643193656450840477794⟩⟩]
noncomputable def column0_0_r0 : Fin 16 → Fin 16 → CBox := ![column0_0_r0_0,column0_0_r0_1,column0_0_r0_2,column0_0_r0_3,column0_0_r0_4,column0_0_r0_5,column0_0_r0_6,column0_0_r0_7,column0_0_r0_8,column0_0_r0_9,column0_0_r0_10,column0_0_r0_11,column0_0_r0_12,column0_0_r0_13,column0_0_r0_14,column0_0_r0_15]
noncomputable def column0_0_r1_0 : Fin 16 → CBox := ![⟨⟨216178096704881190160259279,216178096704881190162378499⟩,⟨374427922718183715710011504,374427922718183715743946722⟩⟩,⟨⟨760954644405476281685886359,760954644405476281695545868⟩,⟨1317900465836448054802240882,1317900465836448054925495131⟩⟩,⟨⟨1226846039970384574024466031,1226846039970384574041714891⟩,⟨2124459778092482373180281474,2124459778092482373381869653⟩⟩,⟨⟨1742868230553603122469351522,1742868230553603122494296725⟩,⟨3017344759125023950024544968,3017344759125023950311624035⟩⟩,⟨⟨2222754687533542233855115818,2222754687533542233887556478⟩,⟨3846991278603234543175146674,3846991278603234543542248858⟩⟩,⟨⟨2730918658829647215287301713,2730918658829647215327466037⟩,⟨4724709412834161581355013662,4724709412834161581806408718⟩⟩,⟨⟨3215991175376982937196180784,3215991175376982937243940844⟩,⟨5561414779498908854634527279,5561414779498908855166665352⟩⟩,⟨⟨3720718699712779202981227767,3720718699712779203036750138⟩,⟨6430857048049550304523853589,6430857048049550305139653081⟩⟩,⟨⟨4208522681233388134516782951,4208522681233388134579953781⟩,⟨7269604964512430654748173697,7269604964512430655444938310⟩⟩,⟨⟨4711392819792956325537377450,4711392819792956325607778727⟩,⟨8132745552467294194387684444,8132745552467294195166643758⟩⟩,⟨⟨5200931341264551390561872753,5200931341264551390640223755⟩,⟨8971052636411219995971660708,8971052636411219996832025972⟩⟩,⟨⟨5702690360505990880103243491,5702690360505990880189388023⟩,⟨9828432549116667575790792349,9828432549116667576733810008⟩⟩,⟨⟨6193469559200747704571536721,6193469559200747704665088127⟩,⟨10664697168311882424051175264,10664697168311882425074444392⟩⟩,⟨⟨6694532219466138384247147786,6694532219466138384347877027⟩,⟨11516294777896590191201875463,11516294777896590192306212427⟩⟩,⟨⟨7186274820674048163468898982,7186274820674048163577735208⟩,⟨12349303114435206237521954054,12349303114435206238707422147⟩⟩,⟨⟨7686896216477907639899222115,7686896216477907640016141459⟩,⟨13194834047155305383577541606,13194834047155305384845076118⟩⟩]
noncomputable def column0_0_r1_1 : Fin 16 → CBox := ![⟨⟨8179431270407463189536895589,8179431270407463189661569463⟩,⟨14023571341419156252982872081,14023571341419156254330513462⟩⟩,⟨⟨8679778271599624062000700173,8679778271599624062132786398⟩,⟨14862614430602471728040703663,14862614430602471729468659920⟩⟩,⟨⟨9172991138669868914879104775,9172991138669868915018324756⟩,⟨15686180542716245903739304850,15686180542716245905245808300⟩⟩,⟨⟨9673176157629234178469089686,9673176157629234178617725509⟩,⟨16518238486698559755530682335,16518238486698559757120276033⟩⟩,⟨⟨10166982950388058534659277571,10166982950388058534814482712⟩,⟨17335805775651577602456455296,17335805775651577604123060049⟩⟩,⟨⟨10667081393814560761759433635,10667081393814560761921317617⟩,⟨18160337490009399423704176075,18160337490009399425448500018⟩⟩,⟨⟨11161414647180990557626397040,11161414647180990557797860567⟩,⟨18971128092466434839570835250,18971128092466434841396654020⟩⟩,⟨⟨11661474520054717288129121857,11661474520054717288306783397⟩,⟨19787567417700190607388383682,19787567417700190609290354327⟩⟩,⟨⟨12156274521770270251755478603,12156274521770270251942226642⟩,⟨20590840276719456088294623813,20590840276719456090276530279⟩⟩,⟨⟨12656321942234984791859765281,12656321942234984792056203256⟩,⟨21398607546610297165672657087,21398607546610297167735819701⟩⟩,⟨⟨13151531136520227419279731728,13151531136520227419481631021⟩,⟨22193650704154673735480728172,22193650704154673737616912761⟩⟩,⟨⟨13651573583309681971957425473,13651573583309681972168637013⟩,⟨22992160324867102862186328292,22992160324867102864402257274⟩⟩,⟨⟨14147132748685516431891663626,14147132748685516432107007303⟩,⟨23778286223002084603508235699,23778286223002084605794130283⟩⟩,⟨⟨14647160988346775934685042036,14647160988346775934911244482⟩,⟨24566951898681369153524814619,24566951898681369155892125831⟩⟩,⟨⟨15143006495104444878447386706,15143006495104444878682080761⟩,⟨25343494481598689794841012298,25343494481598689797284712538⟩⟩,⟨⟨15642995711027499874145904510,15642995711027499874390090892⟩,⟨26121732985813821892049571975,26121732985813821894571398782⟩⟩]
noncomputable def column0_0_r1_2 : Fin 16 → CBox := ![⟨⟨16139057467372682560883777949,16139057467372682561131229523⟩,⟨26888045920748681816748682127,26888045920748681819337217274⟩⟩,⟨⟨16638967892697315021503288514,16638967892697315021761096832⟩,⟨27655279932353967403655580624,27655279932353967406322652270⟩⟩,⟨⟨17135167749790936436166669713,17135167749790936436433758608⟩,⟨28410735546851922303421880364,28410735546851922306164662324⟩⟩,⟨⟨17634944986474635443767362767,17634944986474635444044471735⟩,⟨29166395861544427126380864581,29166395861544427129200513068⟩⟩,⟨⟨18131195462343455940889886481,18131195462343455941178137668⟩,⟨29910384550181176266230933070,29910384550181176269128265526⟩⟩,⟨⟨18630770600488307221070227362,18630770600488307221359005347⟩,⟨30653911861124241209714614289,30653911861124241212672024302⟩⟩,⟨⟨19126973834809539103211321307,19126973834809539103509726206⟩,⟨31385841805106312751752793708,31385841805106312754784266476⟩⟩,⟨⟨19626263446018664432797888898,19626263446018664433104533866⟩,⟨32116688176346159864493269659,32116688176346159867596355741⟩⟩,⟨⟨20122310329016182679498395235,20122310329016182679814742268⟩,⟨32835985273731698190413933649,32835985273731698193590006298⟩⟩,⟨⟨20621216382883457435669313037,20621216382883457435995756079⟩,⟨33553615387626237324485146304,33553615387626237327734615270⟩⟩,⟨⟨21116985820896760534422718791,21116985820896760534759182478⟩,⟨34259723325597251496451664039,34259723325597251499773376930⟩⟩,⟨⟨21615395558186525724252049193,21615395558186525724586229005⟩,⟨34963615558774036550007618346,34963615558774036553381391086⟩⟩,⟨⟨22110753850746593078822492240,22110753850746593079168791960⟩,⟨35655995980880480009028258218,35655995980880480012476409541⟩⟩,⟨⟨22608539636751836378862941518,22608539636751836379219439764⟩,⟨36345643346037159480027253260,36345643346037159483546348044⟩⟩,⟨⟨23103339947972155493326265094,23103339947972155493694628832⟩,⟨37023776081384766606709613389,37023776081384766610301289259⟩⟩,⟨⟨23600359122855001199697247741,23600359122855001200073132134⟩,⟨37698687060910749375347180491,37698687060910749379004111160⟩⟩]
noncomputable def column0_0_r1_3 : Fin 16 → CBox := ![⟨⟨24094441035229122345357257506,24094441035229122345743444904⟩,⟨38362070391662964283805251441,38362070391662964287530859388⟩⟩,⟨⟨24590535773604755304984306778,24590535773604755305381362768⟩,⟨39021769681444076793835031967,39021769681444076797629804157⟩⟩,⟨⟨25083724915859867988804145750,25083724915859867989212483561⟩,⟨39669920631426435888102026523,39669920631426435891965570187⟩⟩,⟨⟨25578722104728642442206526110,25578722104728642442604684883⟩,⟨40313949807985743540729013224,40313949807985743544627046692⟩⟩,⟨⟨26070829847813166040985668608,26070829847813166041396688803⟩,⟨40946404439649227917180929975,40946404439649227921148822932⟩⟩,⟨⟨26564540989704766476930573403,26564540989704766477352575118⟩,⟨41574322560160752081135857773,41574322560160752085170157164⟩⟩,⟨⟨27055364206662108545450072569,27055364206662108545882858722⟩,⟨42190636270328331652556164076,42190636270328331656655509765⟩⟩,⟨⟨27547585353230431782739441353,27547585353230431783182079892⟩,⟨42802020412496186018246652572,42802020412496186022409075722⟩⟩,⟨⟨28036906239872469148038115335,28036906239872469148491917236⟩,⟨43401768219601819890830586206,43401768219601819895057075105⟩⟩,⟨⟨28527417959975720985040698488,28527417959975720985500327458⟩,⟨43996213966587486230167959998,43996213966587486234449726142⟩⟩,⟨⟨29015003914076697213024110396,29015003914076697213494771580⟩,⟨44578990783793092115159004076,44578990783793092119503046224⟩⟩,⟨⟨29503571299465376807217573106,29503571299465376807697065956⟩,⟨45156112658074627382035639521,45156112658074627386438004413⟩⟩,⟨⟨29989174856755619591877770093,29989174856755619592367090096⟩,⟨45721533547900628779694396024,45721533547900628784155568034⟩⟩,⟨⟨30475547567785164436205079446,30475547567785164436704011487⟩,⟨46280965397009150536880765782,46280965397009150541399817096⟩⟩,⟨⟨30958906393406142493879888613,30958906393406142494388932467⟩,⟨46828665804061895006991690856,46828665804061895011568331310⟩⟩,⟨⟨31442818746632094523382313237,31442818746632094523901180044⟩,⟨47370061140459967981756342716,47370061140459967986389507941⟩⟩]
noncomputable def column0_0_r1_4 : Fin 16 → CBox := ![⟨⟨31923655680969363492951726009,31923655680969363493446481028⟩,⟨47899697099569643537290204762,47899697099569643541927930694⟩⟩,⟨⟨32404826780030267614052416727,32404826780030267614562502903⟩,⟨48422729396441952932289545013,48422729396441952936990534445⟩⟩,⟨⟨32882849938003413148483599343,32882849938003413149007717474⟩,⟨48933977714096870301701471088,48933977714096870306462673258⟩⟩,⟨⟨33360983848821784350427232232,33360983848821784350964051266⟩,⟨49438340658465771303360199378,49438340658465771308178916288⟩⟩,⟨⟨33835886771805093092965906640,33835886771805093093515021215⟩,⟨49930899065884821084449779833,49930899065884821089324330450⟩⟩,⟨⟨34310672742819537185876779385,34310672742819537186439380629⟩,⟨50416306770206392298208747612,50416306770206392303140152560⟩⟩,⟨⟨34782134602411432456801525818,34782134602411432457374198792⟩,⟨50889894046760940200978001489,50889894046760940205960168469⟩⟩,⟨⟨35253247330278985751915434630,35253247330278985752500531807⟩,⟨51356081219975404905104206163,51356081219975404910139842481⟩⟩,⟨⟨35720933183145069698494631259,35720933183145069699092832635⟩,⟨51810437285976343915841467973,51810437285976343920930482517⟩⟩,⟨⟨36188033124111665541554824621,36188033124111665542155712306⟩,⟨52257159364861488849677402075,52257159364861488854803968582⟩⟩,⟨⟨36651594217104950310656879696,36651594217104950311271490953⟩,⟨52692045342982261657454618863,52692045342982261662633649076⟩⟩,⟨⟨37114327944026099973271211195,37114327944026099973897593117⟩,⟨53119078584576036849402091410,53119078584576036854629986064⟩⟩,⟨⟨37573402068745722433910260947,37573402068745722434549557795⟩,⟨53534276829399654227177750631,53534276829399654232455074492⟩⟩,⟨⟨38031402673543520197677958487,38031402673543520198326126411⟩,⟨53941418365208258032333156993,53941418365208258037653359099⟩⟩,⟨⟨38485614569435227269657770541,38485614569435227270319052599⟩,⟨54336732460574162041471389308,54336732460574162046839430669⟩⟩,⟨⟨38938502110597625179674130398,38938502110597625180345995249⟩,⟨54723800313256923565779745080,54723800313256923571191238640⟩⟩]
noncomputable def column0_0_r1_5 : Fin 16 → CBox := ![⟨⟨39387463915629646547258261778,39387463915629646547941884856⟩,⟨55099055037248306619390857367,55099055037248306624846405820⟩⟩,⟨⟨39834845910190629867795268332,39834845910190629868490521332⟩,⟨55465888100464745999582768872,55465888100464746005081360431⟩⟩,⟨⟨40278157658060360184731586879,40278157658060360185439577279⟩,⟨55820929358023382461475319799,55820929358023382467017431820⟩⟩,⟨⟨40719629617343008895996819658,40719629617343008896717159533⟩,⟨56167387340136493592310462376,56167387340136493597894706922⟩⟩,⟨⟨41156879780085661546242640043,41156879780085661546975734717⟩,⟨56502082063423845857652030335,56502082063423845863277907967⟩⟩,⟨⟨41592025788342503425939277683,41592025788342503426612607207⟩,⟨56828045395773452711921930687,56828045395773452717489484476⟩⟩,⟨⟨42022791863124524178795633441,42022791863124524179485497067⟩,⟨57142281412516486069894907503,57142281412516486075507773940⟩⟩,⟨⟨42451185198069898676383238803,42451185198069898677087727354⟩,⟨57447651123004775866142485349,57447651123004775871797154859⟩⟩,⟨⟨42875034336859009487192147528,42875034336859009487909986395⟩,⟨57741336993174612728263080423,57741336993174612733956765402⟩⟩,⟨⟨43296238130955518472139553454,43296238130955518472870508300⟩,⟨58026034545940520677221137513,58026034545940520682952620682⟩⟩,⟨⟨43712727811667077687491456914,43712727811667077688233679438⟩,⟨58299099367213351268808629408,58299099367213351274574392797⟩⟩,⟨⟨44126295752901991292520805088,44126295752901991293273888857⟩,⟨58563066469211670198242842287,58563066469211670204041469680⟩⟩,⟨⟨44534974490528961699546915818,44534974490528961700313312806⟩,⟨58815459651755407752767002524,58815459651755407758600724097⟩⟩,⟨⟨44940451561296249821938537806,44940451561296249822714454504⟩,⟨59058658027098961829281202255,59058658027098961835144113186⟩⟩,⟨⟨45340859657438342143463006481,45340859657438342144250693799⟩,⟨59290349038316896100869971006,59290349038316896106764024516⟩⟩,⟨⟨45737782910027527919519750076,45737782910027527920319879868⟩,⟨59512760171284748187572597719,59512760171284748193497769057⟩⟩]
noncomputable def column0_0_r1_6 : Fin 16 → CBox := ![⟨⟨46129453239144780490616430583,46129453239144780491420918237⟩,⟨59723738251229604655578877906,59723738251229604661523692157⟩⟩,⟨⟨46517352606228879004480631136,46517352606228879005299059830⟩,⟨59925363098890158522910692943,59925363098890158528886674590⟩⟩,⟨⟨46899811436856682791672816346,46899811436856682792500113468⟩,⟨60115636947139037681965447952,60115636947139037687965065974⟩⟩,⟨⟨47278210575267993083474580120,47278210575267993084315599399⟩,⟨60296495622583303120615738496,60296495622583303126644309684⟩⟩,⟨⟨47650978424344926851374737623,47650978424344926852226611788⟩,⟨60466093057436351363474558257,60466093057436351369527438210⟩⟩,⟨⟨48019395590329343784227303920,48019395590329343785091486718⟩,⟨60626224484662940117670503696,60626224484662940123748614337⟩⟩,⟨⟨48381988108706628765946750620,48381988108706628766796919284⟩,⟨60775192075596587827643564464,60775192075596587833712853495⟩⟩,⟨⟨48739937062754433248123206357,48739937062754433248987824797⟩,⟨60914653617135678077212644416,60914653617135678083308094890⟩⟩,⟨⟨49091865949876773919292049966,49091865949876773920168402582⟩,⟨61043056291505091444359723913,61043056291505091450476969579⟩⟩,⟨⟨49438856889140577146665572324,49438856889140577147552188668⟩,⟨61161923349913194951711836455,61161923349913194957848122715⟩⟩,⟨⟨49779630834812999963089995831,49779630834812999963988346275⟩,⟨61269843974958385965205911480,61269843974958385971362109935⟩⟩,⟨⟨50115171351041714249205940739,50115171351041714250112938864⟩,⟨61368209569358896425958325648,61368209569358896432129732847⟩⟩,⟨⟨50444297002126083616618601448,50444297002126083617535656300⟩,⟨61455748510624834916392608135,61455748510624834922580046972⟩⟩,⟨⟨50767893062967538853103382075,50767893062967538854032313428⟩,⟨61533722829510703199188327059,61533722829510703205393086761⟩⟩,⟨⟨51084876012786017708040578211,51084876012786017708968210506⟩,⟨61600997486843855140236183817,61600997486843855146441443378⟩⟩,⟨⟨51396032964240217848264568164,51396032964240217849202544315⟩,⟨61658707418398045844663639661,61658707418398045850882601896⟩⟩]
noncomputable def column0_0_r1_7 : Fin 16 → CBox := ![⟨⟨51700378762401316362605081687,51700378762401316363551752937⟩,⟨61705851740730076324169210794,61705851740730076330399023554⟩⟩,⟨⟨51998602350141418596317838972,51998602350141418597274815695⟩,⟨61743440381956466383139391929,61743440381956466389381061465⟩⟩,⟨⟨52289817530447678155015293053,52289817530447678155975244286⟩,⟨61770604362130426991339048275,61770604362130426997583027342⟩⟩,⟨⟨52574614937666663624733779904,52574614937666663625702452052⟩,⟨61788230508122298341656763799,61788230508122298347908986653⟩⟩,⟨⟨52852208061711668651927891073,52852208061711668652900685917⟩,⟨61795579659057486223639465763,61795579659057486229893716024⟩⟩,⟨⟨53123088961099440463275028259,53123088961099440464256814775⟩,⟨61793417273762555365677421076,61793417273762555371938515476⟩⟩,⟨⟨53386571675115929066780604700,53386571675115929067767693890⟩,⟨61781132087291394008618884381,61781132087291394014881710673⟩⟩,⟨⟨53643049292524299048741495847,53643049292524299049733930535⟩,⟨61759369757161249593152761959,61759369757161249599416523440⟩⟩,⟨⟨53891937395004824547504542677,53891937395004824548502349209⟩,⟨61727645146905002411422640852,61727645146905002417686600924⟩⟩,⟨⟨54133529582316605967457363601,54133529582316605968461253427⟩,⟨61686485518842746533488652156,61686485518842746539752757358⟩⟩,⟨⟨54367344099893634778602069202,54367344099893634779610063705⟩,⟨61635530248522632904142927708,61635530248522632910404155035⟩⟩,⟨⟨54593574414576906645605226328,54593574414576906646617770950⟩,⟨61575189453565319647073827844,61575189453565319653331851240⟩⟩,⟨⟨54811842683620554331255450338,54811842683620554332270648893⟩,⟨61505225552171657621801447624,61505225552171657628053407793⟩⟩,⟨⟨55022241472420156563209968565,55022241472420156564227302700⟩,⟨61425932616363687194520768454,61425932616363687200765261240⟩⟩,⟨⟨55224498223789075559429293314,55224498223789075560447112119⟩,⟨61337194781628036992262511722,61337194781628036998496998208⟩⟩,⟨⟨55418603707984574304760616301,55418603707984574305776942263⟩,⟨61239191025557904123594603469,61239191025557904129816116042⟩⟩]
noncomputable def column0_0_r1_8 : Fin 16 → CBox := ![⟨⟨55604392152348909146490211321,55604392152348909147510780614⟩,⟨61131926017191833592918661446,61131926017191833599132878766⟩⟩,⟨⟨55781751511991666619914886635,55781751511991666620945792181⟩,⟨61015464445677466936200125755,61015464445677466942412868005⟩⟩,⟨⟨55950624423136563902562645887,55950624423136563903601738492⟩,⟨60889930469856510347656162204,60889930469856510353864323369⟩⟩,⟨⟨56110794877668172449395980750,56110794877668172450441832591⟩,⟨60755275153273810299642062009,60755275153273810305843234784⟩⟩,⟨⟨56262315671182135958331614176,56262315671182135959383433321⟩,⟨60611741239856456140032773258,60611741239856456146225410983⟩⟩,⟨⟨56404865553832332611858686160,56404865553832332612914800286⟩,⟨60459166688611488037219842995,60459166688611488043401303323⟩⟩,⟨⟨56538609358586796354054899159,56538609358586796355115542201⟩,⟨60297912062590627205853313686,60297912062590627212023177828⟩⟩,⟨⟨56663119181951047678523159029,56663119181951047679586457041⟩,⟨60127702596238212333284495326,60127702596238212339439963137⟩⟩,⟨⟨56778673901785933709486102537,56778673901785933710552466452⟩,⟨59949016044926429716684624389,59949016044926429722825518127⟩⟩,⟨⟨56884737411991141116241044762,56884737411991141117310770658⟩,⟨59761465157436564760237858326,59761465157436564766363674487⟩⟩,⟨⟨56981704775035893930950700574,56981704775035893932023580097⟩,⟨59565644394886997033590116714,59565644394886997039700011033⟩⟩,⟨⟨57068929991917070161481812043,57068929991917070162554043441⟩,⟨59361054117555599317158025946,59361054117555599323247257191⟩⟩,⟨⟨57146926584997720785691947889,57146926584997720786768443753⟩,⟨59148405147716851266078493995,59148405147716851272151596807⟩⟩,⟨⟨57214936825728964699860782169,57214936825728964700936772384⟩,⟨58927085411208756262398625342,58927085411208756268449874935⟩⟩,⟨⟨57273595111339169069652882590,57273595111339169070734381276⟩,⟨58697921891305617850105073693,58697921891305617856140078798⟩⟩,⟨⟨57322029994988735851804563064,57322029994988735852883648545⟩,⟨58460189888305538203347814820,58460189888305538209357697309⟩⟩]
noncomputable def column0_0_r1_9 : Fin 16 → CBox := ![⟨⟨57360999308336436054208426579,57360999308336436055286461203⟩,⟨58214832493927036398379815996,58214832493927036404365464449⟩⟩,⟨⟨57389515738848061905611625716,57389515738848061906686965035⟩,⟨57961012043858325484144509131,57961012043858325490103508321⟩⟩,⟨⟨57408463262529407895545465012,57408463262529407896630922862⟩,⟨57699787837221051224602206611,57699787837221051230546933223⟩⟩,⟨⟨57416736387670180499712679037,57416736387670180500793519142⟩,⟨57430208754472601720681743782,57430208754472601726596627342⟩⟩,⟨⟨57415348101568588047053754356,57415348101568588048131611158⟩,⟨57153450557310358349758323924,57153450557310358355644543664⟩⟩,⟨⟨57403072245427413476667443949,57403072245427413477744097909⟩,⟨56868448024388813962277112482,56868448024388813968135713721⟩⟩,⟨⟨57381053849488078600897977827,57381053849488078601969507445⟩,⟨56576493796899537483239420507,56576493796899537489066051686⟩⟩,⟨⟨57347943416158015956757820431,57347943416158015957825998462⟩,⟨56276407743897212923082772582,56276407743897212928878500607⟩⟩,⟨⟨57305021223746809538354250076,57305021223746809539416888757⟩,⟨55969599971154929687087287289,55969599971154929692849552102⟩⟩,⟨⟨57250811569879035956259581752,57250811569879035957313605693⟩,⟨55654774462893430051923110883,55654774462893430057648232651⟩⟩,⟨⟨57186733369499414920904552423,57186733369499414921983420195⟩,⟨55333459550106873515381325990,55333459550106873521101292653⟩⟩,⟨⟨57111181643476128367323078894,57111181643476128368395676700⟩,⟨55004242182282387954221623837,55004242182282387959905538240⟩⟩,⟨⟨57025717526688472987469030685,57025717526688472988536628053⟩,⟨54668769860252940658330324195,54668769860252940663979032783⟩⟩,⟨⟨56928603472226391720291479108,56928603472226391721350717217⟩,⟨54325511165871561360885024736,54325511165871561366494644479⟩⟩,⟨⟨56821546625690967858954163589,56821546625690967860010531527⟩,⟨53976233907971589619010238924,53976233907971589624585625857⟩⟩,⟨⟨56702673347755963891908373582,56702673347755963892955710133⟩,⟨53619286775321773756141712284,53619286775321773761676370653⟩⟩]
noncomputable def column0_0_r1_10 : Fin 16 → CBox := ![⟨⟨56573840807403479207848805195,56573840807403479208898417691⟩,⟨53256559227280372554198817094,53256559227280372559703081936⟩⟩,⟨⟨56433035498389971718651711002,56433035498389971719693772202⟩,⟨52886278330644809225868244090,52886278330644809231332170192⟩⟩,⟨⟨56282268863812425475545033957,56282268863812425476579954711⟩,⟨52510456754391692662042734745,52510456754391692667466370379⟩⟩,⟨⟨56119383488018099294132950821,56119383488018099295163584123⟩,⟨52127197998652331425557237486,52127197998652331430942610950⟩⟩,⟨⟨55946549595267317756208404960,55946549595267317757229477331⟩,⟨51738639731432340696750195338,51738639731432340702092104188⟩⟩,⟨⟨55761461529774112660622704209,55761461529774112661637403694⟩,⟨51342759711670134113759278224,51342759711670134119060039865⟩⟩,⟨⟨55566453080856047973656362943,55566453080856047974663752829⟩,⟨50941822641600879555857773320,50941822641600879561116214786⟩⟩,⟨⟨55359065711011718712556291941,55359065711011718713553997444⟩,⟨50533678118735812416589156619,50533678118735812421802500648⟩⟩,⟨⟨55141801858471342199811994948,55141801858471342200799162313⟩,⟨50120720177939652913732738538,50120720177939652918899963112⟩⟩,⟨⟨54912045126251679067744780416,54912045126251679068719812755⟩,⟨49700667571396760909736538918,49700667571396760914855592147⟩⟩,⟨⟨54672472011356249308344173015,54672472011356249309304079817⟩,⟨49276046247796042921013974116,49276046247796042926081921166⟩⟩,⟨⟨54420302914975651904479699196,54420302914975651905525285707⟩,⟨48844441146119199887112664084,48844441146119199892219441483⟩⟩,⟨⟨54158394158123486824125423893,54158394158123486825160832257⟩,⟨48408513014940887190613144257,48408513014940887195672141123⟩⟩,⟨⟨53883797201350272323570105236,53883797201350272324595923472⟩,⟨47965709705207934743260431041,47965709705207934748271581089⟩⟩,⟨⟨53599554343458202642804123520,53599554343458202643819378196⟩,⟨47518829981201000949214533549,47518829981201000954176749049⟩⟩,⟨⟨53302541933179948224991906711,53302541933179948225998060544⟩,⟨47065180998020995917603576944,47065180998020995922517588294⟩⟩]
noncomputable def column0_0_r1_11 : Fin 16 → CBox := ![⟨⟨52995994826935803472403380259,52995994826935803473399713312⟩,⟨46607703109347872830252754699,46607703109347872835117743661⟩⟩,⟨⟨52676607617608152095405028554,52676607617608152096393226234⟩,⟨46143558804143416029074767465,46143558804143416033891620353⟩⟩,⟨⟨52347814767615522034644117677,52347814767615522035620267902⟩,⟨45675833988866173878196508489,45675833988866173882961607854⟩⟩,⟨⟨52006121951313997765450974795,52006121951313997766420896980⟩,⟨45201542120060396512140256378,45201542120060396516858118204⟩⟩,⟨⟨51655170802305930036760384601,51655170802305930037717970749⟩,⟨44723919046104129641537002985,44723919046104129646202158232⟩⟩,⟨⟨51291270343182927317352886264,51291270343182927318299759309⟩,⟨44239824390742203940263486549,44239824390742203944876778496⟩⟩,⟨⟨50918277515640258677837591004,50918277515640258678770555508⟩,⟨43752648800183480427278401056,43752648800183480431836928815⟩⟩,⟨⟨50532296327666664073038135410,50532296327666664073972731725⟩,⟨43259092787421499467863870100,43259092787421499472380415031⟩⟩,⟨⟨50137407800346803445088683729,50137407800346803446009686148⟩,⟨42762707165920163603671699135,42762707165920163608133083063⟩⟩,⟨⟨49729501867287412450130261522,49729501867287412451038673235⟩,⟨42260027532708592955368081893,42260027532708592959774610932⟩⟩,⟨⟨49312893106352557900450994553,49312893106352557901349740281⟩,⟨41754770804878517492675959444,41754770804878517497029998569⟩⟩,⟨⟨48883247542983718271755306873,48883247542983718272639424433⟩,⟨41243301274051427100525174199,41243301274051427104821995436⟩⟩,⟨⟨48445123577616311141494016663,48445123577616311142364687607⟩,⟨40729508525552322686954475839,40729508525552322691195008354⟩⟩,⟨⟨47993952631239446589819325921,47993952631239446590675970564⟩,⟨40209578506404967513252288319,40209578506404967517435511143⟩⟩,⟨⟨47534548075850634262976680853,47534548075850634263816890417⟩,⟨39687580733536050704504608583,39687580733536050708628439353⟩⟩,⟨⟨47062095067181843621333892974,47062095067181843622155656352⟩,⟨39159515044829035102106098816,39159515044829035106168367617⟩⟩]
noncomputable def column0_0_r1_12 : Fin 16 → CBox := ![⟨⟨46581674090560506761618588605,46581674090560506762479742012⟩,⟨38629638932420094641062453493,38629638932420094645111118250⟩⟩,⟨⟨46088211293078281201328664317,46088211293078281202179248282⟩,⟨38093757547584261704528866433,38093757547584261708521805244⟩⟩,⟨⟨45587067535100049491904747192,45587067535100049492743920587⟩,⟨37556325276015496915751341452,37556325276015496919687806095⟩⟩,⟨⟨45072895991902418531992357451,45072895991902418532820822905⟩,⟨37012943090142376905415126067,37012943090142376909295174910⟩⟩,⟨⟨44551352428728505147486079376,44551352428728505148303033014⟩,⟨36468272172387989462376709918,36468272172387989466199665996⟩⟩,⟨⟨44016801705877156922221040972,44016801705877156923028022167⟩,⟨35917698790368763332627543902,35917698790368763336394128701⟩⟩,⟨⟨43475210464933256604576907747,43475210464933256605370176233⟩,⟨35366101940059582625353222583,35366101940059582629060371238⟩⟩,⟨⟨42920638340131367380490635309,42920638340131367381278090457⟩,⟨34808641484971070948596997522,34808641484971070952250612031⟩⟩,⟨⟨42359380466582957787232366068,42359380466582957788005363722⟩,⟨34250426516620521665777512860,34250426516620521669370602220⟩⟩,⟨⟨41785172551826620559093498588,41785172551826620559854088679⟩,⟨33686377457136004623875998995,33686377457136004627409692685⟩⟩,⟨⟨41204657728780365021069595799,41204657728780365021815943372⟩,⟨33121847219887909121365420094,33121847219887909124838270637⟩⟩,⟨⟨40611227025314597190944593043,40611227025314597191676319183⟩,⟨32551502215094701963990176592,32551502215094701967401377822⟩⟩,⟨⟨40011893250606163040292224309,40011893250606163041005916856⟩,⟨31980954561653417669714977984,31980954561653417673061875786⟩⟩,⟨⟨39399679634069395890819755121,39399679634069395891551578823⟩,⟨31404600321161671897562216700,31404600321161671900873133224⟩⟩,⟨⟨38781992857287976061024565070,38781992857287976061740555606⟩,⟨30828328113986547880725901605,30828328113986547883973773009⟩⟩,⟨⟨38151462490292992738905486939,38151462490292992739606214444⟩,⟨30246245270577493859938700537,30246245270577493863123480153⟩⟩]
noncomputable def column0_0_r1_13 : Fin 16 → CBox := ![⟨⟨37515916214701895591079421409,37515916214701895591765306058⟩,⟨29664536428009339039721976446,29664536428009339042844118702⟩⟩,⟨⟨36867560883204292055775748093,36867560883204292056451257249⟩,⟨29076999419243010067382650570,29076999419243010070445150792⟩⟩,⟨⟨36214675738530962947220898734,36214675738530962947878743972⟩,⟨28490137005044295417047703908,28490137005044295420044931561⟩⟩,⟨⟨35549012107074406106989320733,35549012107074406107632087806⟩,⟨27897413959149906209667204981,27897413959149906212600689077⟩⟩,⟨⟨34879335400887064600830659278,34879335400887064601454826731⟩,⟨27305676320075878010252864022,27305676320075878013120006648⟩⟩,⟨⟨34196904180035839886592038309,34196904180035839887220905397⟩,⟨26708028939969975905651435860,26708028939969975908469915878⟩⟩,⟨⟨33511009437781972859269851322,33511009437781972859883224731⟩,⟨26111689897582010814722722217,26111689897582010817476901802⟩⟩,⟨⟨32812374454529583666347396750,32812374454529583666945077835⟩,⟨25509373334832923256232614611,25509373334832923258921817556⟩⟩,⟨⟨32110860961560415532847081527,32110860961560415533429300474⟩,⟨24908702440023996837824253562,24908702440023996840448872254⟩⟩,⟨⟨31396608119896869225423078055,31396608119896869225992250744⟩,⟨24301965147752881235791135501,24301965147752881238352491027⟩⟩,⟨⟨30680100483363635971774888192,30680100483363635972328436451⟩,⟨23697228009691568271312535916,23697228009691568273808851804⟩⟩,⟨⟨29950836596968091679421796321,29950836596968091679974679325⟩,⟨23086311559380869122326621924,23086311559380869124768887032⟩⟩,⟨⟨29219984352006516532204157679,29219984352006516532738518908⟩,⟨22477770265282184305476653740,22477770265282184307851349995⟩⟩,⟨⟨28476335823381425332596722937,28476335823381425333114402812⟩,⟨21862909106639664076980536226,21862909106639664079288518160⟩⟩,⟨⟨27731813117541314679469217585,27731813117541314679971162905⟩,⟨21250822755711429461882816529,21250822755711429464125096957⟩⟩,⟨⟨26974424426496031884801904113,26974424426496031885286244806⟩,⟨20632243890130439337172019460,20632243890130439339346597324⟩⟩]
noncomputable def column0_0_r1_14 : Fin 16 → CBox := ![⟨⟨26216929830613376025140695615,26216929830613376025618960848⟩,⟨20016869275477547786502531361,20016869275477547788618548324⟩⟩,⟨⟨25446461777665758129363071705,25446461777665758129824864533⟩,⟨19394791800628643995513132293,19394791800628643997562032352⟩⟩,⟨⟨24676718293128202310913784712,24676718293128202311360541194⟩,⟨18776384288913035177517791858,18776384288913035179501025971⟩⟩,⟨⟨23893845916454611542732459744,23893845916454611543160116390⟩,⟨18151018751876527475604543135,18151018751876527477518409884⟩⟩,⟨⟨23112601282892650747289312250,23112601282892650747708958829⟩,⟨17529833435702370041467287165,17529833435702370043320613461⟩⟩,⟨⟨22318011324547399761652099744,22318011324547399762054970810⟩,⟨16901380900075814390899597529,16901380900075814392685076544⟩⟩,⟨⟨21526038786896205374356913270,21526038786896205374749344019⟩,⟨16277674138709383410957051516,16277674138709383412679920896⟩⟩,⟨⟨20720426513693708416162261036,20720426513693708416536999948⟩,⟨15646324818801589367930815967,15646324818801589369584914804⟩⟩,⟨⟨19918526298868113927115695560,19918526298868113927473510785⟩,⟨15020356350489597801015412857,15020356350489597802601833427⟩⟩,⟨⟨19102591364227198825077236778,19102591364227198825423067069⟩,⟨14386287577197417904950874775,14386287577197417906472612879⟩⟩,⟨⟨18291593274947669878583219292,18291593274947669878911109472⟩,⟨13758323502997698955921843123,13758323502997698957374970975⟩⟩,⟨⟨17466034098586215726651833340,17466034098586215726966692577⟩,⟨13121696630410524528274090979,13121696630410524529661536858⟩⟩,⟨⟨16646801914210679941164004897,16646801914210679941465838167⟩,⟨12492013778908554408620851561,12492013778908554409943251662⟩⟩,⟨⟨15812307671885148455280283242,15812307671885148455564171357⟩,⟨11852969355029271352828732787,11852969355029271354081562283⟩⟩,⟨⟨14985746577513146592074838432,14985746577513146592344584394⟩,⟨11221861931682051143660984800,11221861931682051144847809743⟩⟩,⟨⟨14142985148994726982581304647,14142985148994726982836365134⟩,⟨10580511904289962698747463445,10580511904289962699866972323⟩⟩]
noncomputable def column0_0_r1_15 : Fin 16 → CBox := ![⟨⟨13310054472240610517983125532,13310054472240610518222754853⟩,⟨9948302114494842393611118817,9948302114494842394663579291⟩⟩,⟨⟨12459653165725225880823304503,12459653165725225881046917270⟩,⟨9304716707381165563477393019,9304716707381165564461356624⟩⟩,⟨⟨11621388954718542223395886814,11621388954718542223603356368⟩,⟨8671772715539894076782433422,8671772715539894077698754010⟩⟩,⟨⟨10763901435960595296447099986,10763901435960595296639969575⟩,⟨8025957093951737929769972671,8025957093951737930618667872⟩⟩,⟨⟨9921458629352590132881235517,9921458629352590133059022764⟩,⟨7392725553449432019247792706,7392725553449432020029623119⟩⟩,⟨⟨9057303243356612224570923482,9057303243356612224732910425⟩,⟨6744575280643059540572563944,6744575280643059541285676121⟩⟩,⟨⟨8212040588873131918800389088,8212040588873131918946271815⟩,⟨6111645620650791923602928739,6111645620650791924248443041⟩⟩,⟨⟨7341372702389267821881253934,7341372702389267822012203333⟩,⟨5460853161467358746000015501,5460853161467358746577231366⟩⟩,⟨⟨6495043067450789578634815016,6495043067450789578750079598⟩,⟨4829100127516671713420053832,4829100127516671713930096164⟩⟩,⟨⟨5617451667733587955974783470,5617451667733587956074094368⟩,⟨4174930917788571721343109994,4174930917788571721783802645⟩⟩,⟨⟨4772700687509769114431600636,4772700687509769114515290598⟩,⟨3545886008949153009806245912,3545886008949153010180049500⟩⟩,⟨⟨3886328401331190696545468409,3886328401331190696613190309⟩,⟨2886526547125376754397186973,2886526547125376754701177811⟩⟩,⟨⟨3048362346346898395250918627,3048362346346898395303165381⟩,⟨2263617379946292456133850634,2263617379946292456371603355⟩⟩,⟨⟨2146385301085473657123042470,2146385301085473657159290455⟩,⟨1593563538157256115720265771,1593563538157256115887244720⟩⟩,⟨⟨1331537687849639522548114945,1331537687849639522568780205⟩,⟨988474192108924475388316540,988474192108924475490542371⟩⟩,⟨⟨378307472599977134237678104,378307472599977134242456024⟩,⟨280822483901604049764552830,280822483901604049792783496⟩⟩]
noncomputable def column0_0_r1 : Fin 16 → Fin 16 → CBox := ![column0_0_r1_0,column0_0_r1_1,column0_0_r1_2,column0_0_r1_3,column0_0_r1_4,column0_0_r1_5,column0_0_r1_6,column0_0_r1_7,column0_0_r1_8,column0_0_r1_9,column0_0_r1_10,column0_0_r1_11,column0_0_r1_12,column0_0_r1_13,column0_0_r1_14,column0_0_r1_15]
noncomputable def column0_0_r2_0 : Fin 16 → CBox := ![⟨⟨(-54041599249796242496001597),(-54041599249796242495471805)⟩,⟨280822483901604049764862236,280822483901604049792475440⟩⟩,⟨⟨(-190146006047468727417603867),(-190146006047468727415189717)⟩,⟨988474192108924475389411267,988474192108924475489461925⟩⟩,⟨⟨(-306296625633745083189644171),(-306296625633745083185335802)⟩,⟨1593563538157256115722043537,1593563538157256115885505327⟩⟩,⟨⟨(-434562139038283732486508832),(-434562139038283732480283555)⟩,⟨2263617379946292456136393022,2263617379946292456369137265⟩⟩,⟨⟨(-553254643319516198108265154),(-553254643319516198100178936)⟩,⟨2886526547125376754400461054,2886526547125376754698028791⟩⟩,⟨⟨(-678264203944726628582247595),(-678264203944726628572250976)⟩,⟨3545886008949153009810301260,3545886008949153010176181855⟩⟩,⟨⟨(-796656689266941484779113192),(-796656689266941484767247349)⟩,⟨4174930917788571721347934204,4174930917788571721779239505⟩⟩,⟨⟨(-918878550319976539813904150),(-918878550319976539800138565)⟩,⟨4829100127516671713425688319,4829100127516671713924809934⟩⟩,⟨⟨(-1035722616832870896953814748),(-1035722616832870896938190460)⟩,⟨5460853161467358746006469708,5460853161467358746571223220⟩⟩,⟨⟨(-1154920100324467627758774041),(-1154920100324467627741407495)⟩,⟨6111645620650791923610232149,6111645620650791924241697211⟩⟩,⟨⟨(-1269338535658679899032271168),(-1269338535658679899013002128)⟩,⟨6744575280643059540580728541,6744575280643059541278191112⟩⟩,⟨⟨(-1385074452694480754362516333),(-1385074452694480754341400577)⟩,⟨7392725553449432019256852211,7392725553449432020021378782⟩⟩,⟨⟨(-1496324458565750462820399105),(-1496324458565750462797549921)⟩,⟨8025957093951737929779956084,8025957093951737930609645543⟩⟩,⟨⟨(-1608088331382122510404635286),(-1608088331382122510380127308)⟩,⟨8671772715539894076793365232,8671772715539894077688942601⟩⟩,⟨⟨(-1715491774245777394823356694),(-1715491774245777394796989420)⟩,⟨9304716707381165563489301247,9304716707381165564450738270⟩⟩,⟨⟨(-1822744664673969619338112545),(-1822744664673969619309916319)⟩,⟨9948302114494842393624034996,9948302114494842394652135656⟩⟩]
noncomputable def column0_0_r2_1 : Fin 16 → CBox := ![⟨⟨(-1925662356783027228351160071),(-1925662356783027228321239562)⟩,⟨10580511904289962698761437242,10580511904289962699854663690⟩⟩,⟨⟨(-2027856563382254595005172612),(-2027856563382254594973634339)⟩,⟨11221861931682051143676033430,11221861931682051144834631862⟩⟩,⟨⟨(-2125677576240079066571404593),(-2125677576240079066538341118)⟩,⟨11852969355029271352844897419,11852969355029271354067483700⟩⟩,⟨⟨(-2222266878263943785981423621),(-2222266878263943785946337556)⟩,⟨12492013778908554408638163218,12492013778908554409928254059⟩⟩,⟨⟨(-2314403935001972381987364119),(-2314403935001972381950942602)⟩,⟨13121696630410524528292609546,13121696630410524529645569810⟩⟩,⟨⟨(-2404849718840317055541209523),(-2404849718840317055503454775)⟩,⟨13758323502997698955941587441,13758323502997698957358028053⟩⟩,⟨⟨(-2490737353558602276804834781),(-2490737353558602276765129628)⟩,⟨14386287577197417904971897554,14386287577197417906454650547⟩⟩,⟨⟨(-2574512734309565669860888345),(-2574512734309565669820022455)⟩,⟨15020356350489597801037745189,15020356350489597802582832692⟩⟩,⟨⟨(-2653606821766868045985140124),(-2653606821766868045942513160)⟩,⟨15646324818801589367954534890,15646324818801589369564807492⟩⟩,⟨⟨(-2730199695366460917355228610),(-2730199695366460917310753960)⟩,⟨16277674138709383410982169927,16277674138709383412658705865⟩⟩,⟨⟨(-2801977699877058094033769464),(-2801977699877058093988398777)⟩,⟨16901380900075814390926178507,16901380900075814392662699249⟩⟩,⟨⟨(-2870893176988519517792409178),(-2870893176988519517745359175)⟩,⟨17529833435702370041495361956,17529833435702370043297054041⟩⟩,⟨⟨(-2934854791530895141347728096),(-2934854791530895141300125216)⟩,⟨18151018751876527475634195797,18151018751876527477493592457⟩⟩,⟨⟨(-2995617245904600704343278995),(-2995617245904600704293767211)⟩,⟨18776384288913035177549038000,18776384288913035179474945920⟩⟩,⟨⟨(-3051285243726369723252110917),(-3051285243726369723201230933)⟩,⟨19394791800628643995546044295,19394791800628643997534625095⟩⟩,⟨⟨(-3103440101552353109330548793),(-3103440101552353109278149387)⟩,⟨20016869275477547786537140500,20016869275477547788589793161⟩⟩]
noncomputable def column0_0_r2_2 : Fin 16 → CBox := ![⟨⟨(-3150361298590390648621773334),(-3150361298590390648569128883)⟩,⟨20632243890130439337208426903,20632243890130439339316400484⟩⟩,⟨⟨(-3193476640519277483093881466),(-3193476640519277483039645701)⟩,⟨21250822755711429461921029618,21250822755711429464093461235⟩⟩,⟨⟨(-3231222907407964142268161609),(-3231222907407964142212604256)⟩,⟨21862909106639664077020635638,21862909106639664079255369854⟩⟩,⟨⟨(-3264890925120046849777126444),(-3264890925120046849720166614)⟩,⟨22477770265282184305518670472,22477770265282184307816667783⟩⟩,⟨⟨(-3293060210159864197599467995),(-3293060210159864197540969763)⟩,⟨23086311559380869122370659183,23086311559380869124732574244⟩⟩,⟨⟨(-3316898542476902917548998533),(-3316898542476902917490922628)⟩,⟨23697228009691568271358606098,23697228009691568273770905236⟩⟩,⟨⟨(-3335115880112810329834760309),(-3335115880112810329775520822)⟩,⟨24301965147752881235839326517,24301965147752881238312828847⟩⟩,⟨⟨(-3348768843736130163895552605),(-3348768843736130163835447512)⟩,⟨24908702440023996837874595776,24908702440023996840407472786⟩⟩,⟨⟨(-3356687331080684199535631298),(-3356687331080684199474476260)⟩,⟨25509373334832923256285224829,25509373334832923258878569597⟩⟩,⟨⟨(-3359827055051961752256081118),(-3359827055051961752193874453)⟩,⟨26111689897582010814777605167,26111689897582010817431808796⟩⟩,⟨⟨(-3357128784003878190690216022),(-3357128784003878190627045180)⟩,⟨26708028939969975905708685633,26708028939969975908422888843⟩⟩,⟨⟨(-3349456253285868565020724487),(-3349456253285868564958562956)⟩,⟨27305676320075878010312509873,27305676320075878013071023962⟩⟩,⟨⟨(-3335853189055162483063928141),(-3335853189055162483000580431)⟩,⟨27897413959149906209729364233,27897413959149906212549638020⟩⟩,⟨⟨(-3317099200307678292883524417),(-3317099200307678292819355926)⟩,⟨28490137005044295417112384891,28490137005044295419991810884⟩⟩,⟨⟨(-3292333999351204287851873374),(-3292333999351204287786727045)⟩,⟨29076999419243010067449952429,29076999419243010070389865433⟩⟩,⟨⟨(-3262260030508592733552105525),(-3262260030508592733486665367)⟩,⟨29664536428009339039791926845,29664536428009339042786647511⟩⟩]
noncomputable def column0_0_r2_3 : Fin 16 → CBox := ![⟨⟨(-3226106792406270240791067267),(-3226106792406270240725021946)⟩,⟨30246245270577493860011429773,30246245270577493863063696382⟩⟩,⟨⟨(-3184505786735493322629718769),(-3184505786735493322563063920)⟩,⟨30828328113986547880801407745,30828328113986547883911684522⟩⟩,⟨⟨(-3136770735638797874237477587),(-3136770735638797874170252442)⟩,⟨31404600321161671897640602841,31404600321161671900808639934⟩⟩,⟨⟨(-3083467800382581569052653946),(-3083467800382581568987524845)⟩,⟨31980954561653417669796269610,31980954561653417672994957544⟩⟩,⟨⟨(-3023989892491346123721593718),(-3023989892491346123655791379)⟩,⟨32551502215094701964074499984,32551502215094701967331910804⟩⟩,⟨⟨(-2958842911860480855316350958),(-2958842911860480855250175796)⟩,⟨33121847219887909121452778089,33121847219887909124766256740⟩⟩,⟨⟨(-2887494366024993921434881351),(-2887494366024993921368450027)⟩,⟨33686377457136004623966497458,33686377457136004627335027936⟩⟩,⟨⟨(-2810394528122248850341269629),(-2810394528122248850274750546)⟩,⟨34250426516620521665871174543,34250426516620521669293267990⟩⟩,⟨⟨(-2727081277184922333837102271),(-2727081277184922333770457998)⟩,⟨34808641484971070948693957656,34808641484971070952170474416⟩⟩,⟨⟨(-2637953514370964557166132842),(-2637953514370964557099930137)⟩,⟨35366101940059582625453474246,35366101940059582628977440659⟩⟩,⟨⟨(-2542615575294554496872694357),(-2542615575294554496806527297)⟩,⟨35917698790368763332731194592,35917698790368763336308298414⟩⟩,⟨⟨(-2441418917511016986777653199),(-2441418917511016986711777547)⟩,⟨36468272172387989462483779008,36468272172387989466110919502⟩⟩,⟨⟨(-2334030678714418160549723440),(-2334030678714418160484145919)⟩,⟨37012943090142376905525743566,37012943090142376909203382375⟩⟩,⟨⟨(-2220758519338662919927427751),(-2220758519338662919862221143)⟩,⟨37556325276015496915865502909,37556325276015496919592974214⟩⟩,⟨⟨(-2101328943994057812991322767),(-2101328943994057812926543702)⟩,⟨38093757547584261704646679794,38093757547584261708423825665⟩⟩,⟨⟨(-1976009217898928205189401949),(-1976009217898928205125129785)⟩,⟨38629638932420094641183934141,38629638932420094645009977199⟩⟩]
noncomputable def column0_0_r2_4 : Fin 16 → CBox := ![⟨⟨(-1844581962247356712677619309),(-1844581962247356712615914823)⟩,⟨39159515044829035102231385053,39159515044829035106063925808⟩⟩,⟨⟨(-1707277235866546193965969742),(-1707277235866546193904459907)⟩,⟨39687580733536050704633683268,39687580733536050708520714897⟩⟩,⟨⟨(-1563930681890850024739627262),(-1563930681890850024678526105)⟩,⟨40209578506404967513385258732,40209578506404967517324395193⟩⟩,⟨⟨(-1414738155238729001292973080),(-1414738155238729001232433154)⟩,⟨40729508525552322687091352685,40729508525552322691080490541⟩⟩,⟨⟨(-1259585357298864887193223978),(-1259585357298864887133393990)⟩,⟨41243301274051427100666086147,41243301274051427104703944946⟩⟩,⟨⟨(-1098636778057080053459377791),(-1098636778057080053400290141)⟩,⟨41754770804878517492820892648,41754770804878517496908428947⟩⟩,⟨⟨(-931825323346807507185294874),(-931825323346807507127180223)⟩,⟨42260027532708592955517141818,42260027532708592959649413991⟩⟩,⟨⟨(-759286813304513187194951378),(-759286813304513187137808920)⟩,⟨42762707165920163603824891181,42762707165920163608004252471⟩⟩,⟨⟨(-580998596233061919080458610),(-580998596233061919024416593)⟩,⟨43259092787421499468021326731,43259092787421499472247815031⟩⟩,⟨⟨(-397070390550080371576473989),(-397070390550080371521717106)⟩,⟨43752648800183480427440096650,43752648800183480431700583466⟩⟩,⟨⟨(-207521301389361162409685178),(-207521301389361162356181333)⟩,⟨44239824390742203940429523696,44239824390742203944736581351⟩⟩,⟨⟨(-12437401339430051579896582),(-12437401339430051527728237)⟩,⟨44723919046104129641707381095,44723919046104129646058107696⟩⟩,⟨⟨188123070292156644800846698,188123070292156644857614288⟩,⟨45201542120060396512315098017,45201542120060396516710087298⟩⟩,⟨⟨394095330249564834168080106,394095330249564834230012260⟩,⟨45675833988866173878375788154,45675833988866173882809619276⟩⟩,⟨⟨605384576270902255557357285,605384576270902255624600844⟩,⟨46143558804143416029258583817,46143558804143416033735570481⟩⟩,⟨⟨821945046048500784331796560,821945046048500784404500681⟩,⟨46607703109347872830441100529,46607703109347872834957636292⟩⟩]
noncomputable def column0_0_r2_5 : Fin 16 → CBox := ![⟨⟨1043647904151814555639331550,1043647904151814555717606905⟩,⟨47065180998020995917796577621,47065180998020995922353292560⟩⟩,⟨⟨1270464218986711969199897367,1270464218986711969283941331⟩,⟨47518829981201000949412149419,47518829981201000954008300595⟩⟩,⟨⟨1502233618996220074785913980,1502233618996220074875865519⟩,⟨47965709705207934743462755885,47965709705207934748098880104⟩⟩,⟨⟨1738941882367760233807457369,1738941882367760233903499414⟩,⟨48408513014940887190820163584,48408513014940887195495197506⟩⟩,⟨⟨1980399573281853808344171717,1980399573281853808446410420⟩,⟨48844441146119199887324490122,48844441146119199892038136463⟩⟩,⟨⟨2226605120174738652629191734,2226605120174738652733956941⟩,⟨49276046247796042921230567367,49276046247796042925896289075⟩⟩,⟨⟨2477342476248368338240831566,2477342476248368338351931818⟩,⟨49700667571396760909957987353,49700667571396760914665537970⟩⟩,⟨⟨2732620714951390516581859319,2732620714951390516699412911⟩,⟨50120720177939652913959019797,50120720177939652918705503482⟩⟩,⟨⟨2992199618976326460604904847,2992199618976326460728914508⟩,⟨50533678118735812416820382140,50533678118735812421603516601⟩⟩,⟨⟨3256096949420832960999212107,3256096949420832961129884800⟩,⟨50941822641600879556093889999,50941822641600879560912753153⟩⟩,⟨⟨3524050751167936206181953605,3524050751167936206319225884⟩,⟨51342759711670134114000367417,51342759711670134118852011296⟩⟩,⟨⟨3796085557627739786862714052,3796085557627739787006735688⟩,⟨51738639731432340696996226213,51738639731432340701879532714⟩⟩,⟨⟨4071920105227590624819264174,4071920105227590624970296126⟩,⟨52127197998652331425808308355,52127197998652331430725389816⟩⟩,⟨⟨4351583821024066920093546937,4351583821024066920251445510⟩,⟨52510456754391692662298789849,52510456754391692667244548034⟩⟩,⟨⟨4634778562880533304860985915,4634778562880533305026012162⟩,⟨52886278330644809226129357413,52886278330644809231105663779⟩⟩,⟨⟨4921536804563662777051295625,4921536804563662777223712475⟩,⟨53256559227280372554464948803,53256559227280372559471923483⟩⟩]
noncomputable def column0_0_r2_6 : Fin 16 → CBox := ![⟨⟨5211545959219569884376124545,5211545959219569884555048081⟩,⟨53619286775321773756412959597,53619286775321773761440453658⟩⟩,⟨⟨5504839727528238405636702587,5504839727528238405823402802⟩,⟨53976233907971589619286530215,53976233907971589624345013671⟩⟩,⟨⟨5801093518733540598951500463,5801093518733540599145411735⟩,⟨54325511165871561361166425987,54325511165871561366249261449⟩⟩,⟨⟨6100340463476996968423342940,6100340463476996968625251586⟩,⟨54668769860252940658616786057,54668769860252940663728919532⟩⟩,⟨⟨6402246417548082024064506852,6402246417548082024274056484⟩,⟨55004242182282387954513227937,55004242182282387959650603102⟩⟩,⟨⟨6706842163395529027667733598,6706842163395529027885330492⟩,⟨55333459550106873515677998233,55333459550106873520841600566⟩⟩,⟨⟨7013786465799827076208758800,7013786465799827076430613745⟩,⟨55654774462893430052224908682,55654774462893430057383715823⟩⟩,⟨⟨7323105995817128622919899828,7323105995817128623150208498⟩,⟨55969599971154929687394151355,55969599971154929692580260260⟩⟩,⟨⟨7634454903770375709408318881,7634454903770375709646668826⟩,⟨56276407743897212923394780637,56276407743897212928604345326⟩⟩,⟨⟨7947853997402201844581886001,7947853997402201844828263032⟩,⟨56576493796899537483556483415,56576493796899537488787112161⟩⟩,⟨⟨8262955305126832995578296631,8262955305126832995832932293⟩,⟨56868448024388813962599278648,56868448024388813967851930550⟩⟩,⟨⟨8579772027189616087603262703,8579772027189616087865820394⟩,⟨57153450557310358350085523725,57153450557310358355355976170⟩⟩,⟨⟨8897956580352137098089550382,8897956580352137098360212488⟩,⟨57430208754472601721014040248,57430208754472601726303201231⟩⟩,⟨⟨9217512817478329142433727307,9217512817478329142713026617⟩,⟨57699787837221051224939505596,57699787837221051230248732010⟩⟩,⟨⟨9538096073201428570508477881,9538096073201428570793940223⟩,⟨57961012043858325484486849687,57961012043858325489800481447⟩⟩,⟨⟨9859699114059058845340003183,9859699114059058845633920807⟩,⟨58214832493927036398727117863,58214832493927036404057681237⟩⟩]
noncomputable def column0_0_r2_7 : Fin 16 → CBox := ![⟨⟨10181982742790945424557679911,10181982742790945424859648902⟩,⟨58460189888305538203700137419,58460189888305538209045086615⟩⟩,⟨⟨10504926898294682014506046399,10504926898294682014816594270⟩,⟨58697921891305617850462306235,58697921891305617855822740198⟩⟩,⟨⟨10828200423713924632188939311,10828200423713924632506499451⟩,⟨58927085411208756262760797302,58927085411208756268127767042⟩⟩,⟨⟨11151768683345019936942699906,11151768683345019937268596288⟩,⟨59148405147716851266445514227,59148405147716851271824799303⟩⟩,⟨⟨11475311156384266155944012288,11475311156384266156277138832⟩,⟨59361054117555599317529937902,59361054117555599322915714555⟩⟩,⟨⟨11798776876647167709438660848,11798776876647167709780251127⟩,⟨59565644394886997033966804937,59565644394886997039363827032⟩⟩,⟨⟨12121858579633741953393193182,12121858579633741953742329906⟩,⟨59761465157436564760619342587,59761465157436564766022817151⟩⟩,⟨⟨12444487200597002855760215740,12444487200597002856117039836⟩,⟨59949016044926429717070802508,59949016044926429722480077756⟩⟩,⟨⟨12766371377432736027656102282,12766371377432736028020448382⟩,⟨60127702596238212333675405754,60127702596238212339089888976⟩⟩,⟨⟨13087422163231365903451857103,13087422163231365903824077431⟩,⟨60297912062590627206248825154,60297912062590627211668589098⟩⟩,⟨⟨13407366771468262510334975537,13407366771468262510714456665⟩,⟨60459166688611488037619965560,60459166688611488043042177593⟩⟩,⟨⟨13726094570583996533826595064,13726094570583996534213571145⟩,⟨60611741239856456140437393627,60611741239856456145861849366⟩⟩,⟨⟨14043354051196659765533452312,14043354051196659765927247834⟩,⟨60755275153273810300051203991,60755275153273810305475201052⟩⟩,⟨⟨14359011072281940614009547581,14359011072281940614410178429⟩,⟨60889930469856510348069688372,60889930469856510353491942659⟩⟩,⟨⟨14672838132892184413400961712,14672838132892184413807810008⟩,⟨61015464445677466936618036547,61015464445677466942036127451⟩⟩,⟨⟨14984675731863074769139441106,14984675731863074769552063734⟩,⟨61131926017191833593340832473,61131926017191833598751890389⟩⟩]
noncomputable def column0_0_r2_8 : Fin 16 → CBox := ![⟨⟨15294323139136966172022099472,15294323139136966172441794320⟩,⟨61239191025557904124021055063,61239191025557904129430847099⟩⟩,⟨⟨15601593613229836180876950582,15601593613229836181305610111⟩,⟨61337194781628036992693089348,61337194781628036998107590820⟩⟩,⟨⟨15906315990142619512930676450,15906315990142619513367571417⟩,⟨61425932616363687194955463133,61425932616363687200371712020⟩⟩,⟨⟨16208274374609356629101002999,16208274374609356629545887331⟩,⟨61505225552171657622240123983,61505225552171657627655839683⟩⟩,⟨⟨16507329998259378721703908144,16507329998259378722156341763⟩,⟨61575189453565319647516490883,61575189453565319652930246953⟩⟩,⟨⟨16803235861366092232429337135,16803235861366092232889017633⟩,⟨61635530248522632904589418049,61635530248522632909998661530⟩⟩,⟨⟨17095888457015016547781083033,17095888457015016548247892056⟩,⟨61686485518842746533938951710,61686485518842746539343380543⟩⟩,⟨⟨17385007689009774579353796203,17385007689009774579827294770⟩,⟨61727645146905002411876603466,61727645146905002417273474577⟩⟩,⟨⟨17670528216033060623667893556,17670528216033060624147933030⟩,⟨61759369757161249593610388665,61759369757161249598999634480⟩⟩,⟨⟨17952134807759095369160593285,17952134807759095369647457853⟩,⟨61781132087291394009080000202,61781132087291394014461221777⟩⟩,⟨⟨18229803233207923488898114707,18229803233207923489391526664⟩,⟨61793417273762555366141999212,61793417273762555371514441563⟩⟩,⟨⟨18503181040059935338533880570,18503181040059935339032734705⟩,⟨61795579659057486224107349585,61795579659057486229466201521⟩⟩,⟨⟨18772288095563448538539646547,18772288095563448539045249124⟩,⟨61788230508122298342127941142,61788230508122298347478032037⟩⟩,⟨⟨19036732582516068873598087836,19036732582516068874109046282⟩,⟨61770604362130426991813338596,61770604362130426997148801088⟩⟩,⟨⟨19296581500290932803397785762,19296581500290932803915870239⟩,⟨61743440381956466383616760219,61743440381956466388943587116⟩⟩,⟨⟨19551401463769977906556815540,19551401463769977907079474914⟩,⟨61705851740730076324649490346,61705851740730076329958455908⟩⟩]
noncomputable def column0_0_r2_9 : Fin 16 → CBox := ![⟨⟨19801309687552755855246433874,19801309687552755855773782287⟩,⟨61658707418398045845146816684,61658707418398045850438943528⟩⟩,⟨⟨20045828949971502233126890389,20045828949971502233658531105⟩,⟨61600997486843855140722061610,61600997486843855145994879266⟩⟩,⟨⟨20285129816748110879837198871,20285129816748110880377375674⟩,⟨61533722829510703199676862983,61533722829510703204943648608⟩⟩,⟨⟨20518688889592298569913013032,20518688889592298570456650557⟩,⟨61455748510624834916883625904,61455748510624834922127899559⟩⟩,⟨⟨20746733278067739084016285400,20746733278067739084563607550⟩,⟨61368209569358896426451798295,61368209569358896431674892507⟩⟩,⟨⟨20968690989484188851540710160,20968690989484188852092518350⟩,⟨61269843974958385965701638877,61269843974958385970904765534⟩⟩,⟨⟨21184848931314704268302561840,21184848931314704268857127660⟩,⟨61161923349913194952209769009,61161923349913194957388313544⟩⟩,⟨⟨21394584014239112438517936323,21394584014239112439075995292⟩,⟨61043056291505091444859676336,61043056291505091450014869930⟩⟩,⟨⟨21598246264137755773304972694,21598246264137755773865315098⟩,⟨60914653617135678077714588634,60914653617135678082843722895⟩⟩,⟨⟨21795158901087172393396810686,21795158901087172393958424428⟩,⟨60775192075596587828147286179,60775192075596587833246412750⟩⟩,⟨⟨21985738462012314255463147770,21985738462012314256038552953⟩,⟨60626224484662940118175947093,60626224484662940123280151098⟩⟩,⟨⟨22169251782766751217311742303,22169251782766751217889164671⟩,⟨60466093057436351363981529737,60466093057436351369057135692⟩⟩,⟨⟨22346185382511130141747427216,22346185382511130142326966010⟩,⟨60296495622583303121124199268,60296495622583303126172197524⟩⟩,⟨⟨22515746911016388813315938400,22515746911016388813896417983⟩,⟨60115636947139037682475180667,60115636947139037687491351480⟩⟩,⟨⟨22678496426631719829759256675,22678496426631719830342522297⟩,⟨59925363098890158523421636389,59925363098890158528411410251⟩⟩,⟨⟨22833579473571542219862696210,22833579473571542220446367907⟩,⟨59723738251229604656090830923,59723738251229604661047069458⟩⟩]
noncomputable def column0_0_r2_10 : Fin 16 → CBox := ![⟨⟨22981633300190248257599720823,22981633300190248258187942181⟩,⟨59512760171284748188085523802,59512760171284748193019816229⟩⟩,⟨⟨23121738297799915930175493449,23121738297799915930764476168⟩,⟨59290349038316896101383638376,59290349038316896106284964055⟩⟩,⟨⟨23254612658551026342771040522,23254612658551026343360612522⟩,⟨59058658027098961829795545150,59058658027098961834664003051⟩⟩,⟨⟨23379268434376153282462655845,23379268434376153283054081654⟩,⟨58815459651755407753281813084,58815459651755407758119763272⟩⟩,⟨⟨23496508628236617226342047171,23496508628236617226932716477⟩,⟨58563066469211670198758073326,58563066469211670203559698043⟩⟩,⟨⟨23605273614679661161400699096,23605273614679661161992099645⟩,⟨58299099367213351269324049489,58299099367213351274092033341⟩⟩,⟨⟨23706455199255048796860561255,23706455199255048797451959016⟩,⟨58026034545940520677736677270,58026034545940520682469735970⟩⟩,⟨⟨23798918575897508502878478868,23798918575897508503468932923⟩,⟨57741336993174612728778526194,57741336993174612733473561105⟩⟩,⟨⟨23883648482287129722296452894,23883648482287129722885137844⟩,⟨57447651123004775866657792898,57447651123004775871313668939⟩⟩,⟨⟨23959431248126959819822743192,23959431248126959820409124631⟩,⟨57142281412516486070409833958,57142281412516486075024241743⟩⟩,⟨⟨24027348825197648456637350620,24027348825197648457219744626⟩,⟨56828045395773452712436404035,56828045395773452717005972288⟩⟩,⟨⟨24086104798098504405405936972,24086104798098504406028995403⟩,⟨56502082063423845858165832098,56502082063423845862794627222⟩⟩,⟨⟨24136882783668556780688464429,24136882783668556781309620619⟩,⟨56167387340136493592823540751,56167387340136493597411704258⟩⟩,⟨⟨24178299524479406972850111243,24178299524479406973469775840⟩,⟨55820929358023382461987433032,55820929358023382466534942446⟩⟩,⟨⟨24211644941099333260881322680,24211644941099333261498702771⟩,⟨55465888100464746000093843329,55465888100464746004599453390⟩⟩,⟨⟨24235444600068984018528739771,24235444600068984019144566385⟩,⟨55099055037248306619900670766,55099055037248306624365297363⟩⟩]
noncomputable def column0_0_r2_11 : Fin 16 → CBox := ![⟨⟨24251099573278797938880546329,24251099573278797939494030786⟩,⟨54723800313256923566288252235,54723800313256923570710969947⟩⟩,⟨⟨24257039656559110298469453973,24257039656559110299081556903⟩,⟨54336732460574162041978337415,54336732460574162046360249041⟩⟩,⟨⟨24254782153702901229111678757,24254782153702901229720248078⟩,⟨53941418365208258032838471815,53941418365208258037175335365⟩⟩,⟨⟨24242656207905948864035369778,24242656207905948864643179598⟩,⟨53534276829399654227681207172,53534276829399654231978428683⟩⟩,⟨⟨24222300695793620054235591887,24222300695793620054839368357⟩,⟨53119078584576036849903637228,53119078584576036854154767820⟩⟩,⟨⟨24191938908740600515420301842,24191938908740600516020956520⟩,⟨52692045342982261657954006188,52692045342982261662160101754⟩⟩,⟨⟨24153336928664241522234410659,24153336928664241522830080889⟩,⟨52257159364861488850174557167,52257159364861488854332163735⟩⟩,⟨⟨24104606644636262038501321599,24104606644636262039099475265⟩,⟨51810437285976343916336164187,51810437285976343920460642933⟩⟩,⟨⟨24047647303475182968105815855,24047647303475182968698762913⟩,⟨51356081219975404905596398518,51356081219975404909672011580⟩⟩,⟨⟨23980453451446492481710574639,23980453451446492482298967177⟩,⟨50889894046760940201467434632,50889894046760940205494598311⟩⟩,⟨⟨23905063827831287804181524237,23905063827831287804766432529⟩,⟨50416306770206392298695349377,50416306770206392302676914376⟩⟩,⟨⟨23819349261332177077475318051,23819349261332177078054403066⟩,⟨49930899065884821084933323047,49930899065884821088863648694⟩⟩,⟨⟨23725494726085482317173446256,23725494726085482317746848798⟩,⟨49438340658465771303840635074,49438340658465771307720839626⟩⟩,⟨⟨23621240473502539044177115191,23621240473502539044744697557⟩,⟨48933977714096870302178550065,48933977714096870306007448744⟩⟩,⟨⟨23508924923834064887600214192,23508924923834064888160442226⟩,⟨48422729396441952932763197828,48422729396441952936538231858⟩⟩,⟨⟨23386150348106776834653390404,23386150348106776835205312613⟩,⟨47899697099569643537760204777,47899697099569643541478775107⟩⟩]
noncomputable def column0_0_r2_12 : Fin 16 → CBox := ![⟨⟨23255416355315092191902424202,23255416355315092192474439625⟩,⟨47370061140459967982222652522,47370061140459967985943537733⟩⟩,⟨⟨23114179222126173366123238027,23114179222126173366690714702⟩,⟨46828665804061895007454053951,46828665804061895011125801998⟩⟩,⟨⟨22965108092852812172940390067,22965108092852812173502589116⟩,⟨46280965397009150537339116555,46280965397009150540960795898⟩⟩,⟨⟨22805504546530246739677992027,22805504546530246740235338891⟩,⟨45721533547900628780148509460,45721533547900628783720279563⟩⟩,⟨⟨22638216297927530247041499924,22638216297927530247593191541⟩,⟨45156112658074627382485474290,45156112658074627386006492239⟩⟩,⟨⟨22460380744372878351828718027,22460380744372878352375695591⟩,⟨44578990783793092115604314194,44578990783793092119075556509⟩⟩,⟨⟨22275033993891594808768659318,22275033993891594809308707760⟩,⟨43996213966587486230608684899,43996213966587486234026322326⟩⟩,⟨⟨22079138889913241386959843139,22079138889913241387497085251⟩,⟨43401768219601819891266503460,43401768219601819894637980370⟩⟩,⟨⟨21875930660798627823857369898,21875930660798627824386957500⟩,⟨42802020412496186018677732639,42802020412496186021994323108⟩⟩,⟨⟨21662186209249192768015633067,21662186209249192768538795515⟩,⟨42190636270328331652982157776,42190636270328331656245349779⟩⟩,⟨⟨21441351653265516718294317291,21441351653265516718809807039⟩,⟨41574322560160752081556710775,41574322560160752084764648259⟩⟩,⟨⟨21210005403344372459589599163,21210005403344372460097273765⟩,⟨40946404439649227917596423371,40946404439649227920748185910⟩⟩,⟨⟨20971817442746619427803504622,20971817442746619428301200207⟩,⟨40313949807985743541139117640,40313949807985743544231315661⟩⟩,⟨⟨20723153794710415295838290510,20723153794710415296345153850⟩,⟨39669920631426435888506503448,39669920631426435891574986112⟩⟩,⟨⟨20467922686069874604154180757,20467922686069874604652121770⟩,⟨39021769681444076794233834598,39021769681444076797244419180⟩⟩,⟨⟨20202262299366847081839770986,20202262299366847082329138090⟩,⟨38362070391662964284198165150,38362070391662964287150891144⟩⟩]
noncomputable def column0_0_r2_13 : Fin 16 → CBox := ![⟨⟨19930335122569564585468922857,19930335122569564585949552237⟩,⟨37698687060910749375734191302,37698687060910749378629579557⟩⟩,⟨⟨19648034226035689982948575515,19648034226035689983423009758⟩,⟨37023776081384766607090480037,37023776081384766609932439112⟩⟩,⟨⟨19359794302657532654430897458,19359794302657532654894991239⟩,⟨36345643346037159480401937786,36345643346037159483183223824⟩⟩,⟨⟨19061243904824525897265260699,19061243904824525897720437959⟩,⟨35655995980880480009396550914,35655995980880480012119225041⟩⟩,⟨⟨18757110151215029562661012019,18757110151215029563105046893⟩,⟨34963615558774036550369506431,34963615558774036553030166167⟩⟩,⟨⟨18442735147894587396311119276,18442735147894587396756690249⟩,⟨34259723325597251496806919841,34259723325597251499428343866⟩⟩,⟨⟨18123161369778897287130359689,18123161369778897287566362967⟩,⟨33553615387626237324833742213,33553615387626237327395809305⟩⟩,⟨⟨17793419544774984111931209951,17793419544774984112357577627⟩,⟨32835985273731698190755665216,32835985273731698193257636991⟩⟩,⟨⟨17458893682166788336237869302,17458893682166788336654395975⟩,⟨32116688176346159864828140187,32116688176346159867270427959⟩⟩,⟨⟨17114274595032739873902690794,17114274595032739874310830218⟩,⟨31385841805106312752080575760,31385841805106312754465013260⟩⟩,⟨⟨16765317928981978333676051338,16765317928981978334074180725⟩,⟨30653911861124241210035292238,30653911861124241212359469968⟩⟩,⟨⟨16406341680881195366671983536,16406341680881195367068331200⟩,⟨29910384550181176266544307789,29910384550181176268822615279⟩⟩,⟨⟨16043508017433088297668128162,16043508017433088298052648922⟩,⟨29166395861544427126686945492,29166395861544427128901766677⟩⟩,⟨⟨15670723881909517351831630391,15670723881909517352205432790⟩,⟨28410735546851922303720452085,28410735546851922305873041710⟩⟩,⟨⟨15294598734220721946898195311,15294598734220721947261602761⟩,⟨27655279932353967403946641492,27655279932353967406038168769⟩⟩,⟨⟨14908583633281858224622830466,14908583633281858224974836394⟩,⟨26888045920748681817032037882,26888045920748681819060072121⟩⟩]
noncomputable def column0_0_r2_14 : Fin 16 → CBox := ![⟨⟨14519783431090773809042013217,14519783431090773809388723704⟩,⟨26121732985813821892325252634,26121732985813821894301572099⟩⟩,⟨⟨14121140227209152361654160798,14121140227209152361989945304⟩,⟨25343494481598689795108801174,25343494481598689797022428407⟩⟩,⟨⟨13720311595397776589417100265,13720311595397776589742585842⟩,⟨24566951898681369153784726418,24566951898681369155637380124⟩⟩,⟨⟨13309667154750930043431189178,13309667154750930043744132852⟩,⟨23778286223002084603760079935,23778286223002084605547121282⟩⟩,⟨⟨12897486322316428441138105901,12897486322316428441444473399⟩,⟨22992160324867102862430144689,22992160324867102864162956247⟩⟩,⟨⟨12475489280168229143296180660,12475489280168229143591164108⟩,⟨22193650704154673735716311185,22193650704154673737385533431⟩⟩,⟨⟨12052661712402240053515414504,12052661712402240053802417512⟩,⟨21398607546610297165900041044,21398607546610297167512339126⟩⟩,⟨⟨11619979831438862228066648811,11619979831438862228341624135⟩,⟨20590840276719456088513619781,20590840276719456090061145923⟩⟩,⟨⟨11187240230379428728489039371,11187240230379428728752218313⟩,⟨19787567417700190607599055680,19787567417700190609083013926⟩⟩,⟨⟨10744557174851744835651271648,10744557174851744835905507676⟩,⟨18971128092466434839772974781,18971128092466434841197574937⟩⟩,⟨⟨10302670083048198139201399096,10302670083048198139443232460⟩,⟨18160337490009399423897841696,18160337490009399425257635793⟩⟩,⟨⟨9850681311994956271368720395,9850681311994956271600915608⟩,⟨17335805775651577602641455644,17335805775651577603940611219⟩⟩,⟨⟨9400442716038465818544098417,9400442716038465818766520189⟩,⟨16518238486698559755707102755,16518238486698559756946169668⟩⟩,⟨⟨8939849979118720167462691801,8939849979118720167672604269⟩,⟨15686180542716245903906937532,15686180542716245905080261668⟩⟩,⟨⟨8482090613140282955149139764,8482090613140282955348613709⟩,⟨14862614430602471728199638690,14862614430602471729311595642⟩⟩,⟨⟨8013594107529079093418779767,8013594107529079093607495148⟩,⟨14023571341419156253132908295,14023571341419156254182142412⟩⟩]
noncomputable def column0_0_r2_15 : Fin 16 → CBox := ![⟨⟨7549185761597201844162705881,7549185761597201844340126606⟩,⟨13194834047155305383718803067,13194834047155305384705287200⟩⟩,⟨⟨7073472134172852134126569101,7073472134172852134292397423⟩,⟨12349303114435206237654215176,12349303114435206238576450899⟩⟩,⟨⟨6603339560705217221534073333,6603339560705217221688194689⟩,⟨11516294777896590191325270754,11516294777896590192183937537⟩⟩,⟨⟨6121062002700662190328099473,6121062002700662190471359356⟩,⟨10664697168311882424165479270,10664697168311882424961101471⟩⟩,⟨⟨5646205995383184666955026997,5646205995383184667087100704⟩,⟨9828432549116667575896178186,9828432549116667576629239338⟩⟩,⟨⟨5157947967828088157668577214,5157947967828088157789045156⟩,⟨8971052636411219996067871951,8971052636411219996736494317⟩⟩,⟨⟨4679492848142491694363484296,4679492848142491694472175377⟩,⟨8132745552467294194474927220,8132745552467294195079958562⟩⟩,⟨⟨4185694085093595248669169819,4185694085093595248766692530⟩,⟨7269604964512430654826164791,7269604964512430655367393278⟩⟩,⟨⟨3704995395910040752955777220,3704995395910040753041707913⟩,⟨6430857048049550304592863809,6430857048049550305070991118⟩⟩,⟨⟨3205777464660733546530382861,3205777464660733546604516948⟩,⟨5561414779498908854694207360,5561414779498908855107246341⟩⟩,⟨⟨2724705843855476536668222301,2724705843855476536730818269⟩,⟨4724709412834161581405717794,4724709412834161581755892289⟩⟩,⟨⟨2219368213009897906383728439,2219368213009897906434471508⟩,⟨3846991278603234543216427349,3846991278603234543501093244⟩⟩,⟨⟨1741261387283875055488988479,1741261387283875055528278736⟩,⟨3017344759125023950056924192,3017344759125023950279321110⟩⟩,⟨⟨1226268809558070055312289258,1226268809558070055339650773⟩,⟨2124459778092482373203074672,2124459778092482373359114827⟩⟩,⟨⟨760825733026136674021857398,760825733026136674037787223⟩,⟨1317900465836448054816378562,1317900465836448054911371731⟩⟩,⟨⟨216174027242030330966892886,216174027242030330970794298⟩,⟨374427922718183715714026980,374427922718183715739932597⟩⟩]
noncomputable def column0_0_r2 : Fin 16 → Fin 16 → CBox := ![column0_0_r2_0,column0_0_r2_1,column0_0_r2_2,column0_0_r2_3,column0_0_r2_4,column0_0_r2_5,column0_0_r2_6,column0_0_r2_7,column0_0_r2_8,column0_0_r2_9,column0_0_r2_10,column0_0_r2_11,column0_0_r2_12,column0_0_r2_13,column0_0_r2_14,column0_0_r2_15]
noncomputable def column0_0_r3_0 : Fin 16 → CBox := ![⟨⟨(-108087776645299701583540103),(-108087776645299701582480506)⟩,⟨187215282955920083262892881,187215282955920083292831096⟩⟩,⟨⟨(-380437037396694513453736897),(-380437037396694513448907706)⟩,⟨658992098116728399628180670,658992098116728399735462635⟩⟩,⟨⟨(-613242635481343999924863614),(-613242635481343999916241953)⟩,⟨1062417350121579188704455912,1062417350121579188878850096⟩⟩,⟨⟨(-870931976755011540317987995),(-870931976755011540305523226)⟩,⟨1509194217221818683782888453,1509194217221818684030970508⟩⟩,⟨⟨(-1110319070478132264611764624),(-1110319070478132264595561096)⟩,⟨1924595429164146568975397363,1924595429164146569292251713⟩⟩,⟨⟨(-1363517824735395270598675464),(-1363517824735395270578624338)⟩,⟨2364372377265822353859385913,2364372377265822354248824988⟩⟩,⟨⟨(-1604803803089663534042886021),(-1604803803089663534019057460)⟩,⟨2784024389604645924696425274,2784024389604645925155267530⟩⟩,⟨⟨(-1855445817418033835889976207),(-1855445817418033835862294589)⟩,⟨3220534816721497139337391958,3220534816721497139868248450⟩⟩,⟨⟨(-2097127404323008790467706008),(-2097127404323008790436236717)⟩,⟨3642216286327388831504978291,3642216286327388832105456790⟩⟩,⟨⟨(-2345727668755707965567698256),(-2345727668755707965532659176)⟩,⟨4076732595919636763775440827,4076732595919636764447023167⟩⟩,⟨⟨(-2587033366433380935047121625),(-2587033366433380935008165399)⟩,⟨4499485578206733892368544938,4499485578206733893110002382⟩⟩,⟨⟨(-2833693816152118498492540705),(-2833693816152118498449757240)⟩,⟨4932560110225703505532590853,4932560110225703506345235376⟩⟩,⟨⟨(-3074107418194097129138618328),(-3074107418194097129092212711)⟩,⟨5355863627914077879074178294,5355863627914077879956106007⟩⟩,⟨⟨(-3318768403870281328833707753),(-3318768403870281328783807432)⟩,⟨5787763073620396324051463046,5787763073620396325003645398⟩⟩,⟨⟨(-3557886570805400322627423920),(-3557886570805400322573583422)⟩,⟨6211285304264541020304130007,6211285304264541021325992979⟩⟩,⟨⟨(-3800413591088733258848844683),(-3800413591088733258791092743)⟩,⟨6642139805687678425256215575,6642139805687678426348699594⟩⟩]
noncomputable def column0_0_r3_1 : Fin 16 → CBox := ![⟨⟨(-4037891521804236564802702119),(-4037891521804236564741218829)⟩,⟨7065642869188659991160868092,7065642869188659992322449058⟩⟩,⟨⟨(-4278111742531267935184458241),(-4278111742531267935119430831)⟩,⟨7495508165641405018924026296,7495508165641405020155206299⟩⟩,⟨⟨(-4513638956975200473951040883),(-4513638956975200473882625330)⟩,⟨7918805083922768887385241018,7918805083922768888684640920⟩⟩,⟨⟨(-4751358878317501976842081876),(-4751358878317501976769176755)⟩,⟨8347692026678966670653983534,8347692026678966672024237223⟩⟩,⟨⟨(-4984647213196184810139007124),(-4984647213196184810063032430)⟩,⟨8770624858115938509356174402,8770624858115938510793762854⟩⟩,⟨⟨(-5219662162292792061421569294),(-5219662162292792061342491760)⟩,⟨9198514789710970615721858796,9198514789710970617227429328⟩⟩,⟨⟨(-5450439363487605990792178355),(-5450439363487605990708602625)⟩,⟨9620942481531153226897603591,9620942481531153228472653458⟩⟩,⟨⟨(-5682539044503830969276508894),(-5682539044503830969190110901)⟩,⟨10047795812176770885253588425,10047795812176770886895658615⟩⟩,⟨⟨(-5910545170156570118579124947),(-5910545170156570118488522012)⟩,⟨10469586948012868588183610988,10469586948012868589894231898⟩⟩,⟨⟨(-6139517149294759665306308401),(-6139517149294759665211236927)⟩,⟨10895348183663714756855453260,10895348183663714758635515021⟩⟩,⟨⟨(-6364502488150114248506860463),(-6364502488150114248409398108)⟩,⟨11316376385185744658251503571,11316376385185744660096442943⟩⟩,⟨⟨(-6590134522594449257714154580),(-6590134522594449257612464808)⟩,⟨11740977184192445340626565466,11740977184192445342539993164⟩⟩,⟨⟨(-6811858376238199969670533885),(-6811858376238199969567143136)⟩,⟨12161118041179582892544885678,12161118041179582894521451970⟩⟩,⟨⟨(-7033940058876825672070173504),(-7033940058876825671961871745)⟩,⟨12584479119256691701314781750,12584479119256691703360498689⟩⟩,⟨⟨(-7252170038834943527853816799),(-7252170038834943527741775623)⟩,⟨13003608046024739167969613207,13003608046024739170081571293⟩⟩,⟨⟨(-7470494018033523041860524526),(-7470494018033523041744298971)⟩,⟨13425640381007352117777575091,13425640381007352119956800797⟩⟩]
noncomputable def column0_0_r3_2 : Fin 16 → CBox := ![⟨⟨(-7685005660532958675494445394),(-7685005660532958675377036755)⟩,⟨13843631060004850600527215310,13843631060004850602767508251⟩⟩,⟨⟨(-7899368584324722175076507217),(-7899368584324722174954568426)⟩,⟨14264236657416372766425415689,14264236657416372768732971771⟩⟩,⟨⟨(-8109945166182524754371905724),(-8109945166182524754245986169)⟩,⟨14680959870426580307961295681,14680959870426580310334345786⟩⟩,⟨⟨(-8320148440411834238875528158),(-8320148440411834238745317107)⟩,⟨15100032247164096957668285738,15100032247164096960107521674⟩⟩,⟨⟨(-8526580924464771541154812097),(-8526580924464771541019822465)⟩,⟨15515354972300576923551527717,15515354972300576926057072564⟩⟩,⟨⟨(-8732431340398425833377423714),(-8732431340398425833242676547)⟩,⟨15932779456717881202175067385,15932779456717881204737851103⟩⟩,⟨⟨(-8934518404974519792603985693),(-8934518404974519792465242086)⟩,⟨16346564154487282094284786546,16346564154487282096911766597⟩⟩,⟨⟨(-9135828671805620936384761217),(-9135828671805620936242708611)⟩,⟨16762218066256831594198077863,16762218066256831596888034418⟩⟩,⟨⟨(-9333376794432716787549508057),(-9333376794432716787403505557)⟩,⟨17174322105037977334836094462,17174322105037977337589452196⟩⟩,⟨⟨(-9529965999846553671585592857),(-9529965999846553671435501828)⟩,⟨17588074856837975365808400312,17588074856837975368625417146⟩⟩,⟨⟨(-9722789575135201161725087606),(-9722789575135201161570987326)⟩,⟨17998350044888943419171848523,17998350044888943422051638032⟩⟩,⟨⟨(-9914483589414670311800935653),(-9914483589414670311648515573)⟩,⟨18410063194525890215456317606,18410063194525890218388281477⟩⟩,⟨⟨(-10102405067272650545351847597),(-10102405067272650545194528209)⟩,⟨18818355396288422463657157157,18818355396288422466652749380⟩⟩,⟨⟨(-10289036901471448275727824147),(-10289036901471448275566533895)⟩,⟨19227882669175516145546398627,19227882669175516148603826137⟩⟩,⟨⟨(-10471886935880932274856333916),(-10471886935880932274690363889)⟩,⟨19634031490581899113442070477,19634031490581899116561930170⟩⟩,⟨⟨(-10653297061338301658091298168),(-10653297061338301657922663910)⟩,⟨20041218786735040694205092878,20041218786735040697383500620⟩⟩]
noncomputable def column0_0_r3_3 : Fin 16 → CBox := ![⟨⟨(-10830914662657600153022499728),(-10830914662657600152849987829)⟩,⟨20445057318828856981746081617,20445057318828856984984582112⟩⟩,⟨⟨(-11006951296947727433680010837),(-11006951296947727433503417546)⟩,⟨20849742714639315783837271169,20849742714639315787136117043⟩⟩,⟨⟨(-11179183982570730028051859805),(-11179183982570730027871051677)⟩,⟨21251097327934799356222630227,21251097327934799359581349764⟩⟩,⟨⟨(-11349703345494939029298651250),(-11349703345494939029123204700)⟩,⟨21653111080276394639113581746,21653111080276394642513747254⟩⟩,⟨⟨(-11516407285010085026507866323),(-11516407285010085026327571402)⟩,⟨22051801264416997694706183595,22051801264416997698166489522⟩⟩,⟨⟨(-11681273827215117689096771598),(-11681273827215117688912515542)⟩,⟨22450965822738100377598446260,22450965822738100381117010031⟩⟩,⟨⟨(-11842313979139518092485989415),(-11842313979139518092297910385)⟩,⟨22846804067498242298111904945,22846804067498242301687734844⟩⟩,⟨⟨(-12001400585230277154431675796),(-12001400585230277154240232594)⟩,⟨23242934098175277710350500045,23242934098175277713982489513⟩⟩,⟨⟨(-12156650823073975898898661922),(-12156650823073975898703333548)⟩,⟨23635725812889229399534280683,23635725812889229403222709477⟩⟩,⟨⟨(-12309838990586571062653425012),(-12309838990586571062456569045)⟩,⟨24028628239110001359699116808,24028628239110001363439140805⟩⟩,⟨⟨(-12459182216505905212610340755),(-12459182216505905212409752911)⟩,⟨24418171708345641125214904790,24418171708345641129010082030⟩⟩,⟨⟨(-12606362211752111353778315979),(-12606362211752111353574990935)⟩,⟨24807645768036187055439843922,24807645768036187059287948525⟩⟩,⟨⟨(-12749690456432380779854143651),(-12749690456432380779647701362)⟩,⟨25193732141850518949801251077,25193732141850518953702290579⟩⟩,⟨⟨(-12890761447976222136062933553),(-12890761447976222135853514592)⟩,⟨25579569465583404421914037363,25579569465583404425867431188⟩⟩,⟨⟨(-13027975955678080894749715647),(-13027975955678080894537156284)⟩,⟨25961982783063382173701833621,25961982783063382177707167892⟩⟩,⟨⟨(-13162846126029484033340302309),(-13162846126029484033124774077)⟩,⟨26343967493437228551472954261,26343967493437228555529562508⟩⟩]
noncomputable def column0_0_r3_4 : Fin 16 → CBox := ![⟨⟨(-13293857423965123415983011647),(-13293857423965123415778692903)⟩,⟨26722484738486366724428802873,26722484738486366728507444227⟩⟩,⟨⟨(-13422444059953820455240395067),(-13422444059953820455030847244)⟩,⟨27100393572110621612908104060,27100393572110621617041368729⟩⟩,⟨⟨(-13547172011345183416881071900),(-13547172011345183416666901362)⟩,⟨27474784760618990681913720572,27474784760618990686099676457⟩⟩,⟨⟨(-13669401573555797790060733962),(-13669401573555797789842553595)⟩,⟨27848387213549737830559466105,27848387213549737834796525851⟩⟩,⟨⟨(-13787775413879760291884777115),(-13787775413879760291662811162)⟩,⟨28218415511203391644888371827,28218415511203391649175353355⟩⟩,⟨⟨(-13903583585475940661405307162),(-13903583585475940661179132815)⟩,⟨28587474008437816093333230723,28587474008437816097670630620⟩⟩,⟨⟨(-14015541941529172486434173600),(-14015541941529172486205229551)⟩,⟨28952895878498659646669448082,28952895878498659651053575474⟩⟩,⟨⟨(-14124873656763304506270027476),(-14124873656763304506037420390)⟩,⟨29317165967935082387478908441,29317165967935082391911207740⟩⟩,⟨⟨(-14230364548288532455755979509),(-14230364548288532455519495581)⟩,⟨29677731348364664698105826940,29677731348364664702586015928⟩⟩,⟨⟨(-14333174000978512764995841006),(-14333174000978512764759669572)⟩,⟨30036961919462770529909317980,30036961919462770534428212026⟩⟩,⟨⟨(-14432154824688615844576922626),(-14432154824688615844336729589)⟩,⟨30392414428781565997067638825,30392414428781566001633555795⟩⟩,⟨⟨(-14528405456940400012199855300),(-14528405456940400011956470222)⟩,⟨30746347956006962999306106528,30746347956006963003916872798⟩⟩,⟨⟨(-14620842952860431976635522904),(-14620842952860431976388553567)⟩,⟨31096425127280389262994877989,31096425127280389267650591548⟩⟩,⟨⟨(-14710507424321566671430025910),(-14710507424321566671181097587)⟩,⟨31444797938284112176017765804,31444797938284112180714509695⟩⟩,⟨⟨(-14796377624443827081603888135),(-14796377624443827081351408689)⟩,⟨31789231480612333446890791349,31789231480612333451631223766⟩⟩,⟨⟨(-14879437762386679077362678445),(-14879437762386679077107676269)⟩,⟨32131774048975759058710809828,32131774048975759063492252631⟩⟩]
noncomputable def column0_0_r3_5 : Fin 16 → CBox := ![⟨⟨(-14958725921702116233677482956),(-14958725921702116233419557703)⟩,⟨32470290135839666983064567020,32470290135839666987887141250⟩⟩,⟨⟨(-15035172652254284744515888407),(-15035172652254284744255142898)⟩,⟨32806727398105894241558400415,32806727398105894246421395411⟩⟩,⟨⟨(-15107873162286132213934632301),(-15107873162286132213670701718)⟩,⟨33139046981889175141896624183,33139046981889175146800099291⟩⟩,⟨⟨(-15177706423148238162249027181),(-15177706423148238161982113901)⟩,⟨33469098678501261363791848634,33469098678501261368734865258⟩⟩,⟨⟨(-15243822708171844166897160765),(-15243822708171844166627167560)⟩,⟨33794937830470193351455110095,33794937830470193356437150078⟩⟩,⟨⟨(-15307051343188484535326108388),(-15307051343188484535079781928)⟩,⟨34118318870143257829901653772,34118318870143257834862592441⟩⟩,⟨⟨(-15366595739375523227486348642),(-15366595739375523227235500955)⟩,⟨34437389145123439911951933117,34437389145123439916953562668⟩⟩,⟨⟨(-15423237375352834040310474079),(-15423237375352834040055872578)⟩,⟨34753809992090448801626198111,34753809992090448806666301813⟩⟩,⟨⟨(-15476230993129035686271982132),(-15476230993129035686014148814)⟩,⟨35065818817034323109484768883,35065818817034323114561452062⟩⟩,⟨⟨(-15526311899321362462821756854),(-15526311899321362462560833873)⟩,⟨35374985900523536664719946418,35374985900523536669832353684⟩⟩,⟨⟨(-15572784469274971179621094131),(-15572784469274971179357794229)⟩,⟨35679636986115350486979346267,35679636986115350492125118029⟩⟩,⟨⟨(-15616339399993066250860085378),(-15616339399993066250594599323)⟩,⟨35981253131340339139623092625,35981253131340339144801227603⟩⟩,⟨⟨(-15656329102716728219717864362),(-15656329102716728219449372796)⟩,⟨36278246905736940113668063808,36278246905736940118879716536⟩⟩,⟨⟨(-15693401123540242574013906322),(-15693401123540242573743789605)⟩,⟨36572011785607313448296066916,36572011785607313453537463349⟩⟩,⟨⟨(-15726954403832162880365663501),(-15726954403832162880093176575)⟩,⟨36861045849364565607062230476,36861045849364565612334359756⟩⟩,⟨⟨(-15757594701939614065698533579),(-15757594701939614065423492008)⟩,⟨37146656456056783876102275682,37146656456056783881404991023⟩⟩]
noncomputable def column0_0_r3_6 : Fin 16 → CBox := ![⟨⟨(-15784766067830753285985747503),(-15784766067830753285710966111)⟩,⟨37427426057243005410909756349,37427426057243005416235659289⟩⟩,⟨⟨(-15809033746990327260430539086),(-15809033746990327260152772427)⟩,⟨37704577192705625598035624744,37704577192705625603391788940⟩⟩,⟨⟨(-15829885554103249527891389213),(-15829885554103249527612404106)⟩,⟨37976775721155761496920948401,37976775721155761502302424554⟩⟩,⟨⟨(-15847847414897476872741457774),(-15847847414897476872459658330)⟩,⟨38245160505562048689210295056,38245160505562048694620302852⟩⟩,⟨⟨(-15862449636679283540338031759),(-15862449636679283540054425256)⟩,⟨38508480005179710908138091002,38508480005179710913573478964⟩⟩,⟨⟨(-15874179942565600164672024813),(-15874179942565600164386169746)⟩,⟨38767790402282614424247852379,38767790402282614429709072588⟩⟩,⟨⟨(-15882609926972234266841867333),(-15882609926972234266562450218)⟩,⟨39021922100251998925574313684,39021922100251998931039304755⟩⟩,⟨⟨(-15888190156809504913473736646),(-15888190156809504913191402360)⟩,⟨39271849458541985720063475731,39271849458541985725554485752⟩⟩,⟨⟨(-15890532370051617747198554400),(-15890532370051617746914236724)⟩,⟨39516484310268312298468566919,39516484310268312303982584836⟩⟩,⟨⟨(-15890050957749703299139814859),(-15890050957749703298854026818)⟩,⟨39756719918783432848982563255,39756719918783432854517667357⟩⟩,⟨⟨(-15886396715741246509482820178),(-15886396715741246509195127201)⟩,⟨39991549167339213971945954164,39991549167339213977502507803⟩⟩,⟨⟨(-15879948777716489885778618320),(-15879948777716489885490037570)⟩,⟨40221784824929036238252674721,40221784824929036243827459689⟩⟩,⟨⟨(-15870395965896233981512131317),(-15870395965896233981222246554)⟩,⟨40446500573744396486126957841,40446500573744396491720298411⟩⟩,⟨⟨(-15858083017040198185205727128),(-15858083017040198184913999841)⟩,⟨40666429170545086306232841018,40666429170545086311845446384⟩⟩,⟨⟨(-15842735799263472768406784972),(-15842735799263472768117341872)⟩,⟨40880724968043728251407338191,40880724968043728257027856039⟩⟩,⟨⟨(-15824665458155277051612008242),(-15824665458155277051321242733)⟩,⟨41090041077880596077264536228,41090041077880596082901542778⟩⟩]
noncomputable def column0_0_r3_7 : Fin 16 → CBox := ![⟨⟨(-15803633975378364914085736320),(-15803633975378364913794186440)⟩,⟨41293612512729021841595958278,41293612512729021847247343130⟩⟩,⟨⟨(-15779919659492432488170476811),(-15779919659492432487877674725)⟩,⟨41492012995125320101823271139,41492012995125320107489561033⟩⟩,⟨⟨(-15753319718995211177362438027),(-15753319718995211177070624948)⟩,⟨41684558300731730082620528703,41684558300731730088295087075⟩⟩,⟨⟨(-15724080330676077098229167798),(-15724080330676077097936620275)⟩,⟨41871742911168401321446395726,41871742911168401327133051520⟩⟩,⟨⟨(-15692033086589667665825199227),(-15692033086589667665533308674)⟩,⟨42052963578039444239234322333,42052963578039444244928639517⟩⟩,⟨⟨(-15657392690583621177441932269),(-15657392690583621177149261972)⟩,⟨42228635585079918118745158522,42228635585079918124450249372⟩⟩,⟨⟨(-15620024316508954003180508246),(-15620024316508954002888163773)⟩,⟨42398236979618284935454803176,42398236979618284941166963021⟩⟩,⟨⟨(-15580111809858637516830933135),(-15580111809858637516538905199)⟩,⟨42562103787485332671764747256,42562103787485332677483252198⟩⟩,⟨⟨(-15537553164378959159000125705),(-15537553164378959158708418657)⟩,⟨42719795775789181654815264887,42719795775789181660539381770⟩⟩,⟨⟨(-15492501939501556290374233715),(-15492501939501556290082644890)⟩,⟨42871569550957288099582600262,42871569550957288105312124881⟩⟩,⟨⟨(-15444888225406960343915336016),(-15444888225406960343624441121)⟩,⟨43017067126163756473521248761,43017067126163756479253862122⟩⟩,⟨⟨(-15394835827189225846875715604),(-15394835827189225846585384980)⟩,⟨43156465426510488169803051744,43156465426510488175538345238⟩⟩,⟨⟨(-15342306245244277883995219698),(-15342306245244277883705992981)⟩,⟨43289489338210172024510956651,43289489338210172030246696898⟩⟩,⟨⟨(-15287394022998347953681782212),(-15287394022998347953393790887)⟩,⟨43416235743253624983852762539,43416235743253624989587774103⟩⟩,⟨⟨(-15230091421094775474204019569),(-15230091421094775473917716591)⟩,⟨43536513127490966374359979078,43536513127490966380092231502⟩⟩,⟨⟨(-15170464176227409611183850912),(-15170464176227409610899756856)⟩,⟨43650337868227585347075383981,43650337868227585352802561399⟩⟩]
noncomputable def column0_0_r3_8 : Fin 16 → CBox := ![⟨⟨(-15108534694772631330606293810),(-15108534694772631330322836168)⟩,⟨43757602876593655877755606571,43757602876593655883481518109⟩⟩,⟨⟨(-15044340325027245120705725824),(-15044340325027245120421252542)⟩,⟨43858243463441536430435031879,43858243463441536436163694870⟩⟩,⟨⟨(-14977933039426212173892375360),(-14977933039426212173607493368)⟩,⟨43952237889760801830738537300,43952237889760801836467543464⟩⟩,⟨⟨(-14909322180561738511274438795),(-14909322180561738510989535847)⟩,⟨44039439737108019346699876643,44039439737108019352427335529⟩⟩,⟨⟨(-14838588741654149409290889487),(-14838588741654149409006194357)⟩,⟨44119913640219351676882149000,44119913640219351682606742825⟩⟩,⟨⟨(-14765714407427394399485023070),(-14765714407427394399200969554)⟩,⟨44193430686074901340490701250,44193430686074901346210346058⟩⟩,⟨⟨(-14690808680744826161494867500),(-14690808680744826161211402994)⟩,⟨44260143007209407427272726817,44260143007209407432986916326⟩⟩,⟨⟨(-14613825902063551448645018365),(-14613825902063551448362617935)⟩,⟨44319738326455971733016462600,44319738326455971738722967371⟩⟩,⟨⟨(-14534903606771425963231779734),(-14534903606771425962950344399)⟩,⟨44372457499720152548304333414,44372457499720152554002808923⟩⟩,⟨⟨(-14453969070883883320007365138),(-14453969070883883319726801270)⟩,⟨44417903909473114183915460791,44417903909473114189605367646⟩⟩,⟨⟨(-14371187419271470021528341174),(-14371187419271470021248707188)⟩,⟨44456408463955476450920352797,44456408463955476456600863904⟩⟩,⟨⟨(-14286459109854533829283591350),(-14286459109854533829005823720)⟩,⟨44487489119541331145811734016,44487489119541331151479126484⟩⟩,⟨⟨(-14199976448232391377884097437),(-14199976448232391377606970740)⟩,⟨44511568271573848397128822642,44511568271573848402786284255⟩⟩,⟨⟨(-14111613287234782329053024267),(-14111613287234782328777699637)⟩,⟨44528077251653400811673069997,44528077251653400817316121121⟩⟩,⟨⟨(-14021588739093182330362475036),(-14021588739093182330087473433)⟩,⟨44537531485776168634977725123,44537531485776168640610407951⟩⟩,⟨⟨(-13929750231182558417654446120),(-13929750231182558417381684313)⟩,⟨44539274365153559962545311204,44539274365153559968160712423⟩⟩]
noncomputable def column0_0_r3_9 : Fin 16 → CBox := ![⟨⟨(-13836343343456537649597425053),(-13836343343456537649326567487)⟩,⟨44533916002351605523684235048,44533916002351605529282805069⟩⟩,⟨⟨(-13741189223909458035848061811),(-13741189223909458035579464355)⟩,⟨44520710411029257907642550114,44520710411029257913222253858⟩⟩,⟨⟨(-13644559617186241837687778895),(-13644559617186241837418383949)⟩,⟨44500364162834738280970198405,44500364162834738286540362983⟩⟩,⟨⟨(-13546249504048201687108553643),(-13546249504048201686841844084)⟩,⟨44472040329896629681996543498,44472040329896629687544996739⟩⟩,⟨⟨(-13446556527540865286455456790),(-13446556527540865286191037129)⟩,⟨44436543836977574314618949291,44436543836977574320146376027⟩⟩,⟨⟨(-13345249578869775338248067902),(-13345249578869775337985479560)⟩,⟨44392945117908785975048314393,44392945117908785980555342787⟩⟩,⟨⟨(-13242651970967202814351894916),(-13242651970967202814092038668)⟩,⟨44342149471797090317635848849,44342149471797090323118868740⟩⟩,⟨⟨(-13138506547957870401331290004),(-13138506547957870401073712339)⟩,⟨44283132857876190819933462618,44283132857876190825393109441⟩⟩,⟨⟨(-13033162103145379483349953845),(-13033162103145379483095149268)⟩,⟨44216903104522734110383913011,44216903104522734115817948387⟩⟩,⟨⟨(-12926335439914765203356268839),(-12926335439914765203104876199)⟩,⟨44142339712955156701496691181,44142339712955156706902001682⟩⟩,⟨⟨(-12818400682842243119061986637),(-12818400682842243118806480594)⟩,⟨44060555336838681026745801238,44060555336838681032147623119⟩⟩,⟨⟨(-12709048563635549701636317063),(-12709048563635549701383671224)⟩,⟨43970330880333674317606392802,43970330880333674322980011554⟩⟩,⟨⟨(-12598678431090650238023016447),(-12598678431090650237772939918)⟩,⟨43872886267892411151717708266,43872886267892411157063580844⟩⟩,⟨⟨(-12486954875646679884963764085),(-12486954875646679884716940397)⟩,⟨43766901502423237818229703082,43766901502423237823544514585⟩⟩,⟨⟨(-12374302407169630975549882149),(-12374302407169630975305094648)⟩,⟨43653706383624194502170730918,43653706383624194507458185519⟩⟩,⟨⟨(-12260359364960358818831297408),(-12260359364960358818589837908)⟩,⟨43531877533150836310587627675,43531877533150836315842275089⟩⟩]
noncomputable def column0_0_r3_10 : Fin 16 → CBox := ![⟨⟨(-12145575402814296969530032865),(-12145575402814296969289461741)⟩,⟨43402857400061159509722850681,43402857400061159514952883770⟩⟩,⟨⟨(-12029562456848286355242933771),(-12029562456848286355005311997)⟩,⟨43265116557036652482316511439,43265116557036652487513660032⟩⟩,⟨⟨(-11912795356034850689417569095),(-11912795356034850689182794712)⟩,⟨43120213058314582615792822217,43120213058314582620956918366⟩⟩,⟨⟨(-11794859436887015688127190718),(-11794859436887015687894610999)⟩,⟨42966508558840016441141568537,42966508558840016446274089992⟩⟩,⟨⟨(-11676254785871290762901451146),(-11676254785871290762672170773)⟩,⟨42805679869119668641384939738,42805679869119668646481392931⟩⟩,⟨⟨(-11556539896572626188513636758),(-11556539896572626188286927751)⟩,⟨42635976641658567642303028339,42635976641658567647365140073⟩⟩,⟨⟨(-11436240249354519295584929338),(-11436240249354519295360976716)⟩,⟨42459197804863177786362733689,42459197804863177791389336501⟩⟩,⟨⟨(-11314887201744799277752088048),(-11314887201744799277531324411)⟩,⟨42273477691473123421442912937,42273477691473123426431496566⟩⟩,⟨⟨(-11193031821885686199101844511),(-11193031821885686198884438444)⟩,⟨42080740937155571754324971212,42080740937155571759274467270⟩⟩,⟨⟨(-11070177984999804931103913501),(-11070177984999804930890115209)⟩,⟨41879002986243165072403779722,41879002986243165077312266441⟩⟩,⟨⟨(-10946902602183902574458356340),(-10946902602183902574248744661)⟩,⟨41670318018120667621107490440,41670318018120667625972275653⟩⟩,⟨⟨(-10822681663208514047410501760),(-10822681663208514047184956517)⟩,⟨41452578747774839322296452070,41452578747774839327193640837⟩⟩,⟨⟨(-10698118242888078852798002982),(-10698118242888078852575712448)⟩,⟨41227973003696867765795225801,41227973003696867770651372010⟩⟩,⟨⟨(-10572659981189494834246466351),(-10572659981189494834027246151)⟩,⟨40994266634704622860421301330,40994266634704622865236161633⟩⟩,⟨⟨(-10446936507831760486103882269),(-10446936507831760485887911685)⟩,⟨40753785517369639292240094324,40753785517369639297012548206⟩⟩,⟨⟨(-10320366582518682341023415791),(-10320366582518682340810351328)⟩,⟨40504164175066977685168660165,40504164175066977689899146054⟩⟩]
noncomputable def column0_0_r3_11 : Fin 16 → CBox := ![⟨⟨(-10193606856940619646376356456),(-10193606856940619646166342283)⟩,⟨40247871252884809794557961533,40247871252884809799245586285⟩⟩,⟨⟨(-10066046608386185472944421348),(-10066046608386185472737064927)⟩,⟨39982405137043079459610544948,39982405137043079464255902327⟩⟩,⟨⟨(-9938370059630899392364157844),(-9938370059630899392160198758)⟩,⟨39710382314626196330480449465,39710382314626196335080225783⟩⟩,⟨⟨(-9809936325337673532710890198),(-9809936325337673532509168594)⟩,⟨39429159836619646978360987144,39429159836619646982918932934⟩⟩,⟨⟨(-9681457837513789990959067245),(-9681457837513789990760741264)⟩,⟨39141507494478870207502362660,39141507494478870212013532922⟩⟩,⟨⟨(-9552262782662623508933765918),(-9552262782662623508738461323)⟩,⟨38844635381021623714592121317,38844635381021623719057076198⟩⟩,⟨⟨(-9423092537135648386157335922),(-9423092537135648385965638127)⟩,⟨38541472484140778952643778496,38541472484140778957059792295⟩⟩,⟨⟨(-9293243500114667664162676968),(-9293243500114667663971663709)⟩,⟨38229075846919509146420664397,38229075846919509150798843830⟩⟩,⟨⟨(-9163486833407365275133744084),(-9163486833407365274946235968)⟩,⟨37910540021990323689250415778,37910540021990323693578966849⟩⟩,⟨⟨(-9033086186570512488579630657),(-9033086186570512488395369111)⟩,⟨37582762392551006892619740896,37582762392551006896898759794⟩⟩,⟨⟨(-8902843464298267089802232468),(-8902843464298267089620682569)⟩,⟨37249009973765690899207687452,37249009973765690903439116049⟩⟩,⟨⟨(-8771988490153551898877160397),(-8771988490153551898699160064)⟩,⟨36906013303036785629155608727,36906013303036785633335057102⟩⟩,⟨⟨(-8641354997290955526294403578),(-8641354997290955526119743722)⟩,⟨36557219346463186447308748494,36557219346463186451436874936⟩⟩,⟨⟨(-8510137780266505603025633676),(-8510137780266505602854346363)⟩,⟨36199183968310893470707011905,36199183968310893474782730008⟩⟩,⟨⟨(-8379203628013698238856260917),(-8379203628013698238688764180)⟩,⟨35835542235016523841037618621,35835542235016523845058885691⟩⟩,⟨⟨(-8247710961894296706447337469),(-8247710961894296706283919652)⟩,⟨35462666793226975159957622597,35462666793226975163922293527⟩⟩]
noncomputable def column0_0_r3_12 : Fin 16 → CBox := ![⟨⟨(-8116561011386679953848105705),(-8116561011386679953678691568)⟩,⟨35084389701477101892511672642,35084389701477101896463123042⟩⟩,⟨⟨(-7984874322454034658853615381),(-7984874322454034658686892710)⟩,⟨34696891039541015476509207777,34696891039541015480409144225⟩⟩,⟨⟨(-7853588125537927117416903128),(-7853588125537927117253019401)⟩,⟨34304209586577058043387651009,34304209586577058047235252873⟩⟩,⟨⟨(-7721783411383447799736810988),(-7721783411383447799575593969)⟩,⟨33902322599608770824424016970,33902322599608770828219187767⟩⟩,⟨⟨(-7590435168664401906943440182),(-7590435168664401906785042290)⟩,⟨33495486253722824975441539204,33495486253722824979183521261⟩⟩,⟨⟨(-7458582952572418642799634516),(-7458582952572418642643732095)⟩,⟨33079463701769969908088024391,33079463701769969911777340125⟩⟩,⟨⟨(-7327241488934059189397039426),(-7327241488934059189244268619)⟩,⟨32658740265637904964854327461,32658740265637904968488022472⟩⟩,⟨⟨(-7195406789654343154670057243),(-7195406789654343154519040495)⟩,⟨32228852547519978342106826487,32228852547519978345690215431⟩⟩,⟨⟨(-7064135547446101819523815095),(-7064135547446101819376023780)⟩,⟨31794527994050942063157058141,31794527994050942066683544631⟩⟩,⟨⟨(-6932377864084680754528661399),(-6932377864084680754383686408)⟩,⟨31351062880690569327127565264,31351062880690569330598056687⟩⟩,⟨⟨(-6801234914189918174308504757),(-6801234914189918174166652167)⟩,⟨30903441163010943337702378946,30903441163010943341115401550⟩⟩,⟨⟨(-6669608225842941309780652498),(-6669608225842941309641933621)⟩,⟨30446703488971523648228106981,30446703488971523651582764629⟩⟩,⟨⟨(-6538646296869098829863946979),(-6538646296869098829728932246)⟩,⟨29986106326608720510456429777,29986106326608720513750105371⟩⟩,⟨⟨(-6407199076500887393970967991),(-6407199076500887393833708613)⟩,⟨29516417638199563347088530834,29516417638199563350347695942⟩⟩,⟨⟨(-6276465602386653848258783017),(-6276465602386653848124828323)⟩,⟨29043184282096844697269698021,29043184282096844700468851700⟩⟩,⟨⟨(-6145240844302976688433139960),(-6145240844302976688302347939)⟩,⟨28560882439914327405932816994,28560882439914327409071776874⟩⟩]
noncomputable def column0_0_r3_13 : Fin 16 → CBox := ![⟨⟨(-6014778030722670194225095963),(-6014778030722670194097416918)⟩,⟨28075369419636451030147357334,28075369419636451033226432666⟩⟩,⟨⟨(-5883813290803553420635001773),(-5883813290803553420509658894)⟩,⟨27580808152723655653082598084,27580808152723655656104503849⟩⟩,⟨⟨(-5753658200878406086205222285),(-5753658200878406086083381949)⟩,⟨27083389010168380208835951522,27083389010168380211795239077⟩⟩,⟨⟨(-5622985648496712869227564943),(-5622985648496712869108769416)⟩,⟨26576937418018996263324343838,26576937418018996266222336401⟩⟩,⟨⟨(-5493170308514490686207781822),(-5493170308514490686092600134)⟩,⟨26068002433224048755513314164,26068002433224048758347423681⟩⟩,⟨⟨(-5362816788755508044267171289),(-5362816788755508044151889498)⟩,⟨25550044430516219010270082731,25550044430516219013057093055⟩⟩,⟨⟨(-5233368314880381863651979397),(-5233368314880381863539779643)⟩,⟨25030000346882201875864537357,25030000346882201878589417655⟩⟩,⟨⟨(-5103355419261583125201181565),(-5103355419261583125092053022)⟩,⟨24500934043936752269306534849,24500934043936752271968519591⟩⟩,⟨⟨(-4974296166625037236304446135),(-4974296166625037236198370614)⟩,⟨23970203802578994621151622275,23970203802578994623750989591⟩⟩,⟨⟨(-4844640309945409751803958932),(-4844640309945409751700508419)⟩,⟨23430440811840713610526035788,23430440811840713613063951010⟩⟩,⟨⟨(-4715988046106649583081246713),(-4715988046106649582980822902)⟩,⟨22889463308150554140851753525,22889463308150554143326415834⟩⟩,⟨⟨(-4586700546256559628249104769),(-4586700546256559628149379293)⟩,⟨22339427963100884067725176323,22339427963100884070147113599⟩⟩,⟨⟨(-4458468651901207209336751592),(-4458468651901207209240479645)⟩,⟨21788657843426339778836560758,21788657843426339781192620568⟩⟩,⟨⟨(-4329555808319028455503737304),(-4329555808319028455410588780)⟩,⟨21228786310638838534661112127,21228786310638838536952017642⟩⟩,⟨⟨(-4201753509376722289031288984),(-4201753509376722288941121611)⟩,⟨20668693834058910708451027564,20668693834058910710677679305⟩⟩,⟨⟨(-4073216674158508900800352679),(-4073216674158508900713415654)⟩,⟨20099433090623093080350826289,20099433090623093082511179888⟩⟩]
noncomputable def column0_0_r3_14 : Fin 16 → CBox := ![⟨⟨(-3945849311504897658141181532),(-3945849311504897658055754944)⟩,⟨19530504091343626223565687224,19530504091343626225668579735⟩⟩,⟨⟨(-3817684944647839110829248053),(-3817684944647839110746854778)⟩,⟨18952310726994784967532370087,18952310726994784969569374605⟩⟩,⟨⟨(-3690754290616350213276136224),(-3690754290616350213196562562)⟩,⟨18375046729025025677550470167,18375046729025025679522932893⟩⟩,⟨⟨(-3562953986981834932674608957),(-3562953986981834932598432995)⟩,⟨17788385512305140020670769816,17788385512305140022574980795⟩⟩,⟨⟨(-3436458622733459665888484217),(-3436458622733459665814065640)⟩,⟨17203304073357178161561348200,17203304073357178163405895370⟩⟩,⟨⟨(-3309009092141056801002873680),(-3309009092141056800931482290)⟩,⟨16608646189264604003041636249,16608646189264604004819277125⟩⟩,⟨⟨(-3182944867741019471095041637),(-3182944867741019471025740773)⟩,⟨16016281591564628511773324377,16016281591564628513489148282⟩⟩,⟨⟨(-3055827839515424063733311003),(-3055827839515424063667150709)⟩,⟨15414102405930735308742695878,15414102405930735310390570329⟩⟩,⟨⟨(-2930188451566032089572654104),(-2930188451566032089509531995)⟩,⟨14815006879387363691814898916,14815006879387363693395839849⟩⟩,⟨⟨(-2803380457805536568268137463),(-2803380457805536568207294770)⟩,⟨14205782996800170161698680817,14205782996800170163215577847⟩⟩,⟨⟨(-2678158201915089022441945538),(-2678158201915089022384256345)⟩,⟨13600528776722671083678113051,13600528776722671085127037068⟩⟩,⟨⟨(-2551630163796799079437861779),(-2551630163796799079382589231)⟩,⟨12984734003356991583705020499,12984734003356991585088804264⟩⟩,⟨⟨(-2426816959457020055908215496),(-2426816959457020055855367179)⟩,⟨12373916734468972017722923070,12373916734468972019042152832⟩⟩,⟨⟨(-2300533445903440627117194195),(-2300533445903440627067463661)⟩,⟨11752016271609743438447281130,11752016271609743439697418888⟩⟩,⟨⟨(-2176122307226760425127872792),(-2176122307226760425080704195)⟩,⟨11136260664561825603447631556,11136260664561825604632170079⟩⟩,⟨⟨(-2050040228941815300424362807),(-2050040228941815300379823231)⟩,⟨10508702306317853545532339145,10508702306317853546649927779⟩⟩]
noncomputable def column0_0_r3_15 : Fin 16 → CBox := ![⟨⟨(-1926027505834498966125780887),(-1926027505834498966083984269)⟩,⟨9888671738348141415350983647,9888671738348141416401851139⟩⟩,⟨⟨(-1800093789121674416816066428),(-1800093789121674416777078386)⟩,⟨9255871711318581694469043936,9255871711318581695451705608⟩⟩,⟨⟨(-1676482825452813382426137740),(-1676482825452813382389971322)⟩,⟨8632285135977092438583368568,8632285135977092439498640334⟩⟩,⟨⟨(-1550630125940814598490461392),(-1550630125940814598456888076)⟩,⟨7994603702274222373459701480,7994603702274222374307561935⟩⟩,⟨⟨(-1427437726536585414212000610),(-1427437726536585414181088412)⟩,⟨7368267105892939062171916828,7368267105892939062953095932⟩⟩,⟨⟨(-1301576065736027323691431709),(-1301576065736027323663276181)⟩,⟨6725962933974894347855688348,6725962933974894348568305586⟩⟩,⟨⟨(-1178845079062316101129276877),(-1178845079062316101103912314)⟩,⟨6097832527736139034640135897,6097832527736139035285284518⟩⟩,⟨⟨(-1052844063937715561330554364),(-1052844063937715561307814849)⟩,⟨5450968089372460740324673374,5450968089372460740901626847⟩⟩,⟨⟨(-930671028172030377324989908),(-930671028172030377304975318)⟩,⟨4822291737254375730504567447,4822291737254375731014429633⟩⟩,⟨⟨(-804316972304128527771470031),(-804316972304128527754221380)⟩,⟨4170508251314983058042698429,4170508251314983058483274366⟩⟩,⟨⟨(-682923815175354637540569880),(-682923815175354637526022095)⟩,⟨3543195781150830925454802448,3543195781150830925828535421⟩⟩,⟨⟨(-555794499212249443706889289),(-555794499212249443695107623)⟩,⟨2885060160642004357791363658,2885060160642004358095316167⟩⟩,⟨⟨(-435767271490579782717904868),(-435767271490579782708794433)⟩,⟨2262921596400550177703419622,2262921596400550177941154352⟩⟩,⟨⟨(-306729548442980972221029060),(-306729548442980972214692506)⟩,⟨1593313590056805446185487047,1593313590056805446352459596⟩⟩,⟨⟨(-190242689581973433163913133),(-190242689581973433160243829)⟩,⟨988418371844251979055147965,988418371844251979157372442⟩⟩,⟨⟨(-54044651346934386890537372),(-54044651346934386889651120)⟩,⟨280820721772499749212057624,280820721772499749240288253⟩⟩]
noncomputable def column0_0_r3 : Fin 16 → Fin 16 → CBox := ![column0_0_r3_0,column0_0_r3_1,column0_0_r3_2,column0_0_r3_3,column0_0_r3_4,column0_0_r3_5,column0_0_r3_6,column0_0_r3_7,column0_0_r3_8,column0_0_r3_9,column0_0_r3_10,column0_0_r3_11,column0_0_r3_12,column0_0_r3_13,column0_0_r3_14,column0_0_r3_15]
noncomputable def column0_0_r4_0 : Fin 16 → CBox := ![⟨⟨(-108088285328156058982599759),(-108088285328156058981540162)⟩,⟨1762129104300541687742,1762129104300563305409⟩⟩,⟨⟨(-380453151319111964411351249),(-380453151319111964406521959)⟩,⟨55820264672496295138002,55820264672496371229063⟩⟩,⟨⟨(-613314789282883314763260866),(-613314789282883314754638658)⟩,⟨249948100450669473487693,249948100450669596152899⟩⟩,⟨⟨(-871132832163727548689651365),(-871132832163727548677185017)⟩,⟨695783545742278343399818,695783545742278517632794⟩⟩,⟨⟨(-1110742379793587805544568437),(-1110742379793587805528361454)⟩,⟨1466386483372396494886356,1466386483372396717048725⟩⟩,⟨⟨(-1364294426607166605424695495),(-1364294426607166605404637937)⟩,⟨2690227798322084215224153,2690227798322084488108796⟩⟩,⟨⟨(-1606080516929194707874514870),(-1606080516929194707850675545)⟩,⟨4422666473588663140101472,4422666473588663461360513⟩⟩,⟨⟨(-1857411230393376142141328196),(-1857411230393376142113629862)⟩,⟨6808390262295982730150325,6808390262295983101699106⟩⟩,⟨⟨(-2099980978840482901196603398),(-2099980978840482901165109583)⟩,⟨9885072094898005465872587,9885072094898005885966183⟩⟩,⟨⟨(-2349715165212016044462159387),(-2349715165212016044427086308)⟩,⟨13813092914652888728494201,13813092914652889198572323⟩⟩,⟨⟨(-2592406288112938839156297101),(-2592406288112938839117294414)⟩,⟨18612346668165192458469932,18612346668165192977135374⟩⟩,⟨⟨(-2840754361792469275133374932),(-2840754361792469275090530138)⟩,⟨24458447556492956792819811,24458447556492957361213589⟩⟩,⟨⟨(-3083158362756607818416153897),(-3083158362756607818369669696)⟩,⟨31353391677515556003178232,31353391677515556620121065⟩⟩,⟨⟨(-3330167486215396474169756328),(-3330167486215396474119757745)⟩,⟨39487579562801637867498235,39487579562801638533921097⟩⟩,⟨⟨(-3571986906618049826291947312),(-3571986906618049826237983931)⟩,⟨48844996062583868652848159,48844996062583869367731688⟩⟩,⟨⟨(-3817627397948821483312469083),(-3817627397948821483254566088)⟩,⟨59630376146700977880342945,59630376146700978644465466⟩⟩]
noncomputable def column0_0_r4_1 : Fin 16 → CBox := ![⟨⟨(-4058621167164034576813855672),(-4058621167164034576752189907)⟩,⟨71809597972109152811527059,71809597972109153623972113⟩⟩,⟨⟨(-4302822699838685573537137465),(-4302822699838685573471893292)⟩,⟨85601267120225539785656614,85601267120225540647077791⟩⟩,⟨⟨(-4542781601919094067374177738),(-4542781601919094067305507896)⟩,⟨100953083419527913930102677,100953083419527914839664474⟩⟩,⟨⟨(-4785450558516348021828663502),(-4785450558516348021755454716)⟩,⟨118097044439582390422683784,118097044439582391380971646⟩⟩,⟨⟨(-5024184917995322593046149223),(-5024184917995322592969826566)⟩,⟨136962627053532944070347400,136962627053532945076558712⟩⟩,⟨⟨(-5265213576138587389237030433),(-5265213576138587389157556449)⟩,⟨157794726275027871721327946,157794726275027872775938824⟩⟩,⟨⟨(-5502546547528761706034679332),(-5502546547528761705950640777)⟩,⟨180504580397247742706507281,180504580397247743808842604⟩⟩,⟨⟨(-5741818330713242039227034695),(-5741818330713242039140118233)⟩,⟨205349471102234108631378656,205349471102234109781792058⟩⟩,⟨⟨(-5977582006447996121535663247),(-5977582006447996121444465977)⟩,⟨232222412870854058595912933,232222412870854059793774853⟩⟩,⟨⟨(-6214974678023852757594736310),(-6214974678023852757498984594)⟩,⟨261392547144754898568315980,261392547144754899813990536⟩⟩,⟨⟨(-6449007720194114033000118412),(-6449007720194114032901909281)⟩,⟨292734710811210387219708888,292734710811210388512459176⟩⟩,⟨⟨(-6684395430218605949061858605),(-6684395430218605948959325525)⟩,⟨326529362345191879244741535,326529362345191880584946262⟩⟩,⟨⟨(-6916541575480023268223320296),(-6916541575480023268119020103)⟩,⟨362633239571387454249982703,362633239571387455636890174⟩⟩,⟨⟨(-7149796232995450590223908561),(-7149796232995450590114575892)⟩,⟨401337559888009499260859424,401337559888009500694887528⟩⟩,⟨⟨(-7379903322321855092448216240),(-7379903322321855092335032707)⟩,⟨442481073633859027251971465,442481073633859028732457979⟩⟩,⟨⟨(-7610895553025613799993794186),(-7610895553025613799876298993)⟩,⟨486365184133921562185669502,486365184133921563712851176⟩⟩]
noncomputable def column0_0_r4_2 : Fin 16 → CBox := ![⟨⟨(-7838814889794311717522323031),(-7838814889794311717403567753)⟩,⟨532810799507346256047971152,532810799507346257621060662⟩⟩,⟨⟨(-8067414729134296309397478804),(-8067414729134296309274043651)⟩,⟨582128921652518752636485061,582128921652518754255876290⟩⟩,⟨⟨(-8293000649667702139909192669),(-8293000649667702139781628131)⟩,⟨634122796000825541502369455,634122796000825543167457375⟩⟩,⟨⟨(-8519078061542027632133447633),(-8519078061542027632001426426)⟩,⟨689112421855844525801272530,689112421855844527512218919⟩⟩,⟨⟨(-8742187647147554112927687220),(-8742187647147554112790698347)⟩,⟨746883596279985053741186582,746883596279985055497481395⟩⟩,⟨⟨(-8965612924336716944297360008),(-8965612924336716944160546690)⟩,⟨807764701541014129579087497,807764701541014131380378093⟩⟩,⟨⟨(-9186105809946619696263370702),(-9186105809946619696122375468)⟩,⟨871524335912167624362292989,871524335912167626208404411⟩⟩,⟨⟨(-9406749892287105448450722995),(-9406749892287105448306243454)⟩,⟨938498637445002215748732205,938498637445002217639667238⟩⟩,⟨⟨(-9624488142462866608491535330),(-9624488142462866608342900338)⟩,⟨1008439290896170985981410396,1008439290896170987916691851⟩⟩,⟨⟨(-9842222876484623690149307370),(-9842222876484623689996363264)⟩,⟨1081689550699808937892779960,1081689550699808939872468934⟩⟩,⟨⟨(-10057070909260472803985604891),(-10057070909260472803828420323)⟩,⟨1157984509453756894395532953,1157984509453756896419088474⟩⟩,⟨⟨(-10271769265286107331996434173),(-10271769265286107331840892203)⟩,⟨1237673886851829253733363955,1237673886851829255800095199⟩⟩,⟨⟨(-10483593810512908943043402188),(-10483593810512908942882680136)⟩,⟨1320476541130909945316629101,1320476541130909947426801109⟩⟩,⟨⟨(-10695130068233236241279021404),(-10695130068233236241114069677)⟩,⟨1406747994875915207165537087,1406747994875915209319028397⟩⟩,⟨⟨(-10903800151122990463651065824),(-10903800151122990463481131645)⟩,⟨1496191266519354413234172648,1496191266519354415430559783⟩⟩,⟨⟨(-11112050061373981234867641181),(-11112050061373981234694812041)⟩,⟨1589167008372888008489150780,1589167008372888010728112783⟩⟩]
noncomputable def column0_0_r4_3 : Fin 16 → CBox := ![⟨⟨(-11317437004640384560960318083),(-11317437004640384560783314933)⟩,⟨1685362830663166452901145855,1685362830663166455182331897⟩⟩,⟨⟨(-11522277932889587521282296759),(-11522277932889587521100894180)⟩,⟨1785143831889703182332284111,1785143831889703184655676088⟩⟩,⟨⟨(-11724255372714411614671515876),(-11724255372714411614485556876)⟩,⟨1888182682962108549330903325,1888182682962108551696005523⟩⟩,⟨⟨(-11925566428242691906097911623),(-11925566428242691905917444145)⟩,⟨1994848235044697158097002132,1994848235044697160502063259⟩⟩,⟨⟨(-12124010340568684224181719533),(-12124010340568684223996014584)⟩,⟨2104798726123178314582079785,2104798726123178317028315766⟩⟩,⟨⟨(-12321672494270023908926112674),(-12321672494270023908736089315)⟩,⟨2218406056876965782464717209,2218406056876965784951881221⟩⟩,⟨⟨(-12516461228816132564665570161),(-12516461228816132564471355977)⟩,⟨2335314576445435295532095421,2335314576445435298059641737⟩⟩,⟨⟨(-12710357421784252649292690966),(-12710357421784252649094758317)⟩,⟨2455898522569579601386222458,2455898522569579603953944756⟩⟩,⟨⟨(-12901371741818879369034712742),(-12901371741818879368832491054)⟩,⟨2579788937451092605238366422,2579788937451092607845846250⟩⟩,⟨⟨(-13091386986347086834689109382),(-13091386986347086834485092241)⟩,⟨2707361674421677659229647081,2707361674421677661876238976⟩⟩,⟨⟨(-13278510112718882570262002093),(-13278510112718882570053830502)⟩,⟨2838235088598793423253149479,2838235088598793425938799414⟩⟩,⟨⟨(-13464531586944342173803094822),(-13464531586944342173591817139)⟩,⟨2972785918665164485631817675,2972785918665164488356142964⟩⟩,⟨⟨(-13647649245210552386382443292),(-13647649245210552386167635754)⟩,⟨3110620490533606079671096679,3110620490533606082433649490⟩⟩,⟨⟨(-13829566382342766168974942225),(-13829566382342766168756744848)⟩,⟨3252115689438438871027164948,3252115689438438873827737868⟩⟩,⟨⟨(-14008566852088077035723834549),(-14008566852088077035502052826)⟩,⟨3396866508043246226666943620,3396866508043246229505043620⟩⟩,⟨⟨(-14186271424944109324780468799),(-14186271424944109324555275688)⟩,⟨3545249230942992747182031705,3545249230942992750057423549⟩⟩]
noncomputable def column0_0_r4_4 : Fin 16 → CBox := ![⟨⟨(-14361045590572946748274986428),(-14361045590572946748061677709)⟩,⟨3696848251602059940764019534,3696848251602059943672219629⟩⟩,⟨⟨(-14534431791978345796052445688),(-14534431791978345795833283625)⟩,⟨3852038498519526862066986777,3852038498519526865012257305⟩⟩,⟨⟨(-14704873194407792679925718275),(-14704873194407792679701329046)⟩,⟨4010394538094074041130052560,4010394538094074044111713915⟩⟩,⟨⟨(-14873837713897835544224599274),(-14873837713897835543995629960)⟩,⟨4172289179089136238215452741,4172289179089136241233126088⟩⟩,⟨⟨(-15039842602688874793829035910),(-15039842602688874793595702627)⟩,⟨4337287971014641469924569063,4337287971014641472977657657⟩⟩,⟨⟨(-15204284699849471834126035115),(-15204284699849471833887860874)⟩,⟨4505760831112826592008728334,4505760831112826595097153342⟩⟩,⟨⟨(-15365752085399789983330127361),(-15365752085399789983088659451)⟩,⟨4677265140157586061274578274,4677265140157586064397339829⟩⟩,⟨⟨(-15525573660113779854256708001),(-15525573660113779854010954006)⟩,⟨4852167143929839912933484129,4852167143929839916090638349⟩⟩,⟨⟨(-15682405365602133413266541986),(-15682405365602133413016235848)⟩,⟨5030016940501990319941702268,5030016940501990323132787897⟩⟩,⟨⟨(-15837511025409440767422829120),(-15837511025409440767172584612)⟩,⟨5211176316042701473119600223,5211176316042701476342859347⟩⟩,⟨⟨(-15989611738234159568994428434),(-15989611738234159568739437025)⟩,⟨5395189009720580224143154474,5395189009720580227399593061⟩⟩,⟨⟨(-16139908862969460002093195537),(-16139908862969460001834360638)⟩,⟨5582411551625259432493434598,5582411551625259435782486186⟩⟩,⟨⟨(-16287186185465403672884777923),(-16287186185465403672621631707)⟩,⟨5772382283440749532225403099,5772382283440749535546672869⟩⟩,⟨⟨(-16432584989301644042516573503),(-16432584989301644042250917575)⟩,⟨5965451674239977546149727803,5965451674239977549502295467⟩⟩,⟨⟨(-16574949488553341703019257432),(-16574949488553341702749285291)⟩,⟨6161153667100336567885758841,6161153667100336571269714661⟩⟩,⟨⟨(-16715363079551532482479693410),(-16715363079551532482206544548)⟩,⟨6359831856463063034104399714,6359831856463063037519027751⟩⟩]
noncomputable def column0_0_r4_5 : Fin 16 → CBox := ![⟨⟨(-16852728336147199049787530745),(-16852728336147199049510722977)⟩,⟨6561016822954018230832931776,6561016822954018234277837127⟩⟩,⟨⟨(-16988072773390696820400068058),(-16988072773390696820119708657)⟩,⟨6765044463831361655361064819,6765044463831361658835910080⟩⟩,⟨⟨(-17120355428983751365440894769),(-17120355428983751365156538474)⟩,⟨6971443070503311881214700464,6971443070503311884719096423⟩⟩,⟨⟨(-17250549777357544676684808646),(-17250549777357544676396671841)⟩,⟨7180540011244019423182644686,7180540011244019426716194304⟩⟩,⟨⟨(-17377669580920238809525168898),(-17377669580920238809233103048)⟩,⟨7391862398344360563170433513,7391862398344360566732621183⟩⟩,⟨⟨(-17502635963581591406509666540),(-17502635963581591406244244627)⟩,⟨7605728229675375298250409694,7605728229675375301827641814⟩⟩,⟨⟨(-17624515816250218772380146947),(-17624515816250218772109188913)⟩,⟨7821664585153595835666725965,7821664585153595839272147453⟩⟩,⟨⟨(-17744179464825680159594817221),(-17744179464825680159319184004)⟩,⟨8039979240784081157731991276,8039979240784081161364915150⟩⟩,⟨⟨(-17860745463249223309335929431),(-17860745463249223309056175921)⟩,⟨8260200427262688993461068162,8260200427262688997120662548⟩⟩,⟨⟨(-17975034765783921172257642357),(-17975034765783921171973924430)⟩,⟨8482624836737701767800677249,8482624836737701771486550758⟩⟩,⟨⟨(-18086216243898398245409627786),(-18086216243898398245122732500)⟩,⟨8706783070011566469753038239,8706783070011566473464232684⟩⟩,⟨⟨(-18195062790576238009160803237),(-18195062790576238008870946372)⟩,⟨8932959862312672053653415779,8932959862312672057389469880⟩⟩,⟨⟨(-18300792359735829271883102231),(-18300792359735829271589285788)⟩,⟨9160689439812314982695545215,9160689439812314986456344163⟩⟩,⟨⟨(-18404130986383395508940690087),(-18404130986383395508644525932)⟩,⟨9390243696077110044521721722,9390243696077110048306108337⟩⟩,⟨⟨(-18504344573786966157058733262),(-18504344573786966156759310840)⟩,⟨9621161773608156741815813407,9621161773608156745623643222⟩⟩,⟨⟨(-18602113403169274023472022776),(-18602113403169274023169118565)⟩,⟨9853701827219213042732543082,9853701827219213046563568009⟩⟩]
noncomputable def column0_0_r4_6 : Fin 16 → CBox := ![⟨⟨(-18696750288527408069864299735),(-18696750288527408069561198198)⟩,⟨10087409242170937443803505403,10087409242170937447655335406⟩⟩,⟨⟨(-18788890769439972157306529631),(-18788890769439972156999395471)⟩,⟨10322527524347395115081989293,10322527524347395118956317263⟩⟩,⟨⟨(-18877893619833286275222985404),(-18877893619833286274913876551)⟩,⟨10558609663448323540891202736,10558609663448323544786285255⟩⟩,⟨⟨(-18964350563992084740495847151),(-18964350563992084740182858415)⟩,⟨10795883592360529504842123106,10795883592360529508758641985⟩⟩,⟨⟨(-19047665466876555494635729521),(-19047665466876555494320014570)⟩,⟨11033911301948713634838712036,11033911301948713638775383607⟩⟩,⟨⟨(-19128387083605228855808821054),(-19128387083605228855489853809)⟩,⟨11272904213268192486853198212,11272904213268192490809956388⟩⟩,⟨⟨(-19205963577924666313451543929),(-19205963577924666313139780582)⟩,⟨11512434749938273348638625218,11512434749938273352608587394⟩⟩,⟨⟨(-19280901506636589597868565087),(-19280901506636589597552724547)⟩,⟨11752696866632195574910338846,11752696866632195578899783593⟩⟩,⟨⟨(-19352692612006325432339304908),(-19352692612006325432020460277)⟩,⟨11993274886021022101351384930,11993274886021022105359021749⟩⟩,⟨⟨(-19421801952477937408980535152),(-19421801952477937408659322053)⟩,⟨12234344325102447163800972262,12234344325102447167826029108⟩⟩,⟨⟨(-19487764196407347898473298652),(-19487764196407347898149138196)⟩,⟨12475502906480027985421863818,12475502906480027989464071195⟩⟩,⟨⟨(-19551003536838236781475411578),(-19551003536838236781149557876)⟩,⟨12716906720332784033328332015,12716906720332784037386474869⟩⟩,⟨⟨(-19611096979962957112399795134),(-19611096979962957112071683138)⟩,⟨12958168424575972036870399353,12958168424575972040944172245⟩⟩,⟨⟨(-19668428422817626681914998895),(-19668428422817626681583976387)⟩,⟨13199423674386312941813664162,13199423674386312945903109828⟩⟩,⟨⟨(-19722616682115287202822541901),(-19722616682115287202493691948)⟩,⟨13440301632829067574680410832,13440301632829067578781430011⟩⟩,⟨⟨(-19774005867741209800792257318),(-19774005867741209800461115762)⟩,⟨13680916491575430872871053588,13680916491575430876986224048⟩⟩]
noncomputable def column0_0_r4_7 : Fin 16 → CBox := ![⟨⟨(-19822256137707282221146071129),(-19822256137707282220813249452)⟩,⟨13920915523151978238975351453,13920915523151978243103560859⟩⟩,⟨⟨(-19867672265723743212341243102),(-19867672265723743212006178753)⟩,⟨14160390405529449213297779689,14160390405529449217439027610⟩⟩,⟨⟨(-19909955337486662337596236790),(-19909955337486662337261708463)⟩,⟨14399008159555355448893907760,14399008159555355453045529533⟩⟩,⟨⟨(-19949371185938978984061432296),(-19949371185938978983725286939)⟩,⟨14636836876143002867116167477,14636836876143002871279261884⟩⟩,⟨⟨(-19985661464296134330058435921),(-19985661464296134329722384217)⟩,⟨14873564998014268169511282776,14873564998014268173683878499⟩⟩,⟨⟨(-20019053406570060799299419174),(-20019053406570060798961665978)⟩,⟨15109235930931520580833456706,15109235930931520585016462785⟩⟩,⟨⟨(-20049328924928558215444476499),(-20049328924928558215106386430)⟩,⟨15343561247963450574485128887,15343561247963450578676829340⟩⟩,⟨⟨(-20076676944420042320027698537),(-20076676944420042319689289740)⟩,⟨15576558545206277166542279829,15576558545206277170742195844⟩⟩,⟨⟨(-20100919377628340405082643557),(-20100919377628340404743861437)⟩,⟨15807964269782240598429633924,15807964269782240602637067102⟩⟩,⟨⟨(-20122207080164254967898611726),(-20122207080164254967559238843)⟩,⟨16037769055381219776741998307,16037769055381219780956695541⟩⟩,⟨⟨(-20140401755222903162252778134),(-20140401755222903161913514730)⟩,⟨16265736002536586694890698172,16265736002536586699111394510⟩⟩,⟨⟨(-20155616379228916837430273158),(-20155616379228916837090986647)⟩,⟨16491827599637104461312540339,16491827599637104465538869581⟩⟩,⟨⟨(-20167752283870677596832304432),(-20167752283870677596493643022)⟩,⟨16715835416165790951104811605,16715835416165790955335489515⟩⟩,⟨⟨(-20176884708283040085035302454),(-20176884708283040084697495659)⟩,⟨16937692580095708515081156756,16937692580095708519315538970⟩⟩,⟨⟨(-20182954497414680396592359180),(-20182954497414680396255963602)⟩,⟨17157220982235930503929863747,17157220982235930508166743738⟩⟩,⟨⟨(-20185999247333360627845958271),(-20185999247333360627511718103)⟩,⟨17374323140598177713329272427,17374323140598177717567508406⟩⟩]
noncomputable def column0_0_r4_8 : Fin 16 → CBox := ![⟨⟨(-20185999247333360627845958271),(-20185999247333360627511718103)⟩,⟨17588853157330318774687240427,17588853157330318778927899005⟩⟩,⟨⟨(-20182954497414680396592359180),(-20182954497414680396255963602)⟩,⟨17800681654137070616072539307,17800681654137070620317100519⟩⟩,⟨⟨(-20176884708283040085035302454),(-20176884708283040084697495659)⟩,⟨18009696873110062208840327838,18009696873110062213087456131⟩⟩,⟨⟨(-20167752283870677596832304432),(-20167752283870677596493643022)⟩,⟨18215736213961485595465332227,18215736213961485599714086140⟩⟩,⟨⟨(-20155616379228916837430273158),(-20155616379228916837090986647)⟩,⟨18418724027054831475448484967,18418724027054831479697914638⟩⟩,⟨⟨(-20140401755222903162252778134),(-20140401755222903161913514730)⟩,⟨18618463122358876428802436197,18618463122358876433051529336⟩⟩,⟨⟨(-20122207080164254967898611726),(-20122207080164254967559238843)⟩,⟨18814915967885458432090183687,18814915967885458436338346160⟩⟩,⟨⟨(-20100919377628340405082643557),(-20100919377628340404743861437)⟩,⟨19007849371115820754795080258,19007849371115820759041187393⟩⟩,⟨⟨(-20076676944420042320027698537),(-20076676944420042319689289740)⟩,⟨19197265969675916919579643817,19197265969675916923823117621⟩⟩,⟨⟨(-20049328924928558215444476499),(-20049328924928558215106386430)⟩,⟨19382895107673109071359801907,19382895107673109075600280800⟩⟩,⟨⟨(-20019053406570060799299419174),(-20019053406570060798961665978)⟩,⟨19564781688682637245132397046,19564781688682637249369140058⟩⟩,⟨⟨(-19985661464296134330058435921),(-19985661464296134329722384217)⟩,⟨19742616081018041982609883185,19742616081018041986841075391⟩⟩,⟨⟨(-19949371185938978984061432296),(-19949371185938978983725286939)⟩,⟨19916487596953897018420057153,19916487596953897022646691508⟩⟩,⟨⟨(-19909955337486662337596236790),(-19909955337486662337261708463)⟩,⟨20086046061398696906933322090,20086046061398696911153265882⟩⟩,⟨⟨(-19867672265723743212341243102),(-19867672265723743212006178753)⟩,⟨20251427386831146279536354422,20251427386831146283751054683⟩⟩,⟨⟨(-19822256137707282221146071129),(-19822256137707282220813249452)⟩,⟨20412239228001054480799101956,20412239228001054485005254795⟩⟩]
noncomputable def column0_0_r4_9 : Fin 16 → CBox := ![⟨⟨(-19774005867741209800792257318),(-19774005867741209800461115762)⟩,⟨20568666340517449765630918345,20568666340517449769828281515⟩⟩,⟨⟨(-19722616682115287202822541901),(-19722616682115287202493691948)⟩,⟨20720272518800126887066772816,20720272518800126891254287512⟩⟩,⟨⟨(-19668428422817626681914998895),(-19668428422817626681583976387)⟩,⟨20867293658965616891199838000,20867293658965616895381483961⟩⟩,⟨⟨(-19611096979962957112399795134),(-19611096979962957112071683138)⟩,⟨21009247936880438428516604807,21009247936880438432686534759⟩⟩,⟨⟨(-19551003536838236781475411578),(-19551003536838236781149557876)⟩,⟨21146424744429860185963545465,21146424744429860190121643234⟩⟩,⟨⟨(-19487764196407347898473298652),(-19487764196407347898149138196)⟩,⟨21278294807619171991524938389,21278294807619171995671387048⟩⟩,⟨⟨(-19421801952477937408980535152),(-19421801952477937408659322053)⟩,⟨21405203431129762101001647490,21405203431129762105134327833⟩⟩,⟨⟨(-19352692612006325432339304908),(-19352692612006325432020460277)⟩,⟨21526571981236779144171095295,21526571981236779148290151990⟩⟩,⟨⟨(-19280901506636589597868565087),(-19280901506636589597552724547)⟩,⟨21642804158593692355437012284,21642804158593692359540909986⟩⟩,⟨⟨(-19205963577924666313451543929),(-19205963577924666313139780582)⟩,⟨21753269975344588900365129233,21753269975344588904452232228⟩⟩,⟨⟨(-19128387083605228855808821054),(-19128387083605228855489853809)⟩,⟨21858434082380325691726864761,21858434082380325695809288621⟩⟩,⟨⟨(-19047665466876555494635729521),(-19047665466876555494320014570)⟩,⟨21957613052256640453649179594,21957613052256640457714584829⟩⟩,⟨⟨(-18964350563992084740495847151),(-18964350563992084740182858415)⟩,⟨22051335117021254429726982767,22051335117021254433775164728⟩⟩,⟨⟨(-18877893619833286275222985404),(-18877893619833286274913876551)⟩,⟨22138861225983276183374994869,22138861225983276187404182544⟩⟩,⟨⟨(-18788890769439972157306529631),(-18788890769439972156999395471)⟩,⟨22220785906184532923214812386,22220785906184532927226499676⟩⟩,⟨⟨(-18696750288527408069864299735),(-18696750288527408069561198198)⟩,⟨22296312193986599243018271787,22296312193986599247009543274⟩⟩]
noncomputable def column0_0_r4_10 : Fin 16 → CBox := ![⟨⟨(-18602113403169274023472022776),(-18602113403169274023169118565)⟩,⟨22366103715227964309829212306,22366103715227964313803834275⟩⟩,⟨⟨(-18504344573786966157058733262),(-18504344573786966156759310840)⟩,⟨22429303188952330492176479655,22429303188952330496130139452⟩⟩,⟨⟨(-18404130986383395508940690087),(-18404130986383395508644525932)⟩,⟨22486646241491648379364008093,22486646241491648383296242601⟩⟩,⟨⟨(-18300792359735829271883102231),(-18300792359735829271589285788)⟩,⟨22537212746018467637488095886,22537212746018467641399549863⟩⟩,⟨⟨(-18195062790576238009160803237),(-18195062790576238008870946372)⟩,⟨22581813337871331057019506621,22581813337871331060907403922⟩⟩,⟨⟨(-18086216243898398245409627786),(-18086216243898398245122732500)⟩,⟨22619462381098000780239752600,22619462381098000784104926557⟩⟩,⟨⟨(-17975034765783921172257642357),(-17975034765783921171973924430)⟩,⟨22651048645416984010922648925,22651048645416984014764119258⟩⟩,⟨⟨(-17860745463249223309335929431),(-17860745463249223309056175921)⟩,⟨22675518176140289617210902519,22675518176140289621027205308⟩⟩,⟨⟨(-17744179464825680159594817221),(-17744179464825680159319184004)⟩,⟨22693841130914327062960329256,22693841130914327066750454287⟩⟩,⟨⟨(-17624515816250218772380146947),(-17624515816250218772109188913)⟩,⟨22704892267393046156398562465,22704892267393046160161411709⟩⟩,⟨⟨(-17502635963581591406509666540),(-17502635963581591406244244627)⟩,⟨22709726525630194880487677081,22709726525630194884221414190⟩⟩,⟨⟨(-17377669580920238809525168898),(-17377669580920238809233103048)⟩,⟨22707144232953652504676271822,22707144232953652508422448343⟩⟩,⟨⟨(-17250549777357544676684808646),(-17250549777357544676396671841)⟩,⟨22698288661635232227010215492,22698288661635232230728391336⟩⟩,⟨⟨(-17120355428983751365440894769),(-17120355428983751365156538474)⟩,⟨22681882376134207318082646229,22681882376134207321772629634⟩⟩,⟨⟨(-16988072773390696820400068058),(-16988072773390696820119708657)⟩,⟨22659160702358851756540923192,22659160702358851760201745116⟩⟩,⟨⟨(-16852728336147199049787530745),(-16852728336147199049510722977)⟩,⟨22628764901408639634855583693,22628764901408639638487381107⟩⟩]
noncomputable def column0_0_r4_11 : Fin 16 → CBox := ![⟨⟨(-16715363079551532482479693410),(-16715363079551532482206544548)⟩,⟨22592026264281164505611269889,22592026264281164509213128296⟩⟩,⟨⟨(-16574949488553341703019257432),(-16574949488553341702749285291)⟩,⟨22547500979961828593136052798,22547500979961828596708285023⟩⟩,⟨⟨(-16432584989301644042516573503),(-16432584989301644042250917575)⟩,⟨22496620426924145854884209631,22496620426924145858424613138⟩⟩,⟨⟨(-16287186185465403672884777923),(-16287186185465403672621631707)⟩,⟨22437851702119264962765185144,22437851702119264966275791905⟩⟩,⟨⟨(-16139908862969460002093195537),(-16139908862969460001834360638)⟩,⟨22372730628569073848692068959,22372730628569073852169684339⟩⟩,⟨⟨(-15989611738234159568994428434),(-15989611738234159568739437025)⟩,⟨22299630914200695658996923776,22299630914200695662441829548⟩⟩,⟨⟨(-15837511025409440767422829120),(-15837511025409440767172584612)⟩,⟨22220197445398718318392117998,22220197445398718321802423144⟩⟩,⟨⟨(-15682405365602133413266541986),(-15682405365602133413016235848)⟩,⟨22132705937611679216373892339,22132705937611679219755928543⟩⟩,⟨⟨(-15525573660113779854256708001),(-15525573660113779854010954006)⟩,⟨22038915252040322516278043330,22038915252040322519624612041⟩⟩,⟨⟨(-15365752085399789983330127361),(-15365752085399789983088659451)⟩,⟨21936998168262280552975865671,21936998168262280556287006698⟩⟩,⟨⟨(-15204284699849471834126035115),(-15204284699849471833887860874)⟩,⟨21828832761768576203557612186,21828832761768576206834153806⟩⟩,⟨⟨(-15039842602688874793829035910),(-15039842602688874793595702627)⟩,⟨21712483554681429438258411386,21712483554681429441497696630⟩⟩,⟨⟨(-14873837713897835544224599274),(-14873837713897835543995629960)⟩,⟨21589953444916033471512895656,21589953444916033474714946121⟩⟩,⟨⟨(-14704873194407792679925718275),(-14704873194407792679701329046)⟩,⟨21459192953477879618515153857,21459192953477879621679302386⟩⟩,⟨⟨(-14534431791978345796052445688),(-14534431791978345795833283625)⟩,⟨21322335824331331318124286280,21322335824331331321249020845⟩⟩,⟨⟨(-14361045590572946748274986428),(-14361045590572946748061677709)⟩,⟨21177212361083276811619813123,21177212361083276814703764087⟩⟩]
noncomputable def column0_0_r4_12 : Fin 16 → CBox := ![⟨⟨(-14186271424944109324780468799),(-14186271424944109324555275688)⟩,⟨21026093647022739429057617061,21026093647022739432126396022⟩⟩,⟨⟨(-14008566852088077035723834549),(-14008566852088077035502052826)⟩,⟨20866683020998512832079967866,20866683020998512835110720351⟩⟩,⟨⟨(-13829566382342766168974942225),(-13829566382342766168756744848)⟩,⟨20701395931425746113772905308,20701395931425746116764868170⟩⟩,⟨⟨(-13647649245210552386382443292),(-13647649245210552386167635754)⟩,⟨20527801406050109828715512184,20527801406050109831668560148⟩⟩,⟨⟨(-13464531586944342173803094822),(-13464531586944342173591817139)⟩,⟨20348466890038440325434571159,20348466890038440328347925520⟩⟩,⟨⟨(-13278510112718882570262002093),(-13278510112718882570053830502)⟩,⟨20160819075447450988799364711,20160819075447450991673339575⟩⟩,⟨⟨(-13091386986347086834689109382),(-13091386986347086834485092241)⟩,⟨19967585727477484869340764487,19967585727477484872173306210⟩⟩,⟨⟨(-12901371741818879369034712742),(-12901371741818879368832491054)⟩,⟨19766042406712590490185008269,19766042406712590492979307920⟩⟩,⟨⟨(-12710357421784252649292690966),(-12710357421784252649094758317)⟩,⟨19559086314320908306801848050,19559086314320908309553545594⟩⟩,⟨⟨(-12516461228816132564665570161),(-12516461228816132564471355977)⟩,⟨19343832202830089353367018613,19343832202830089356076682867⟩⟩,⟨⟨(-12321672494270023908926112674),(-12321672494270023908736089315)⟩,⟨19123356737422651702477381024,19123356737422651705143865816⟩⟩,⟨⟨(-12124010340568684224181719533),(-12124010340568684223996014584)⟩,⟨18894603175232230221432054596,18894603175232230224054737942⟩⟩,⟨⟨(-11925566428242691906097911623),(-11925566428242691905917444145)⟩,⟨18660838727709348900590255910,18660838727709348903167221774⟩⟩,⟨⟨(-11724255372714411614671515876),(-11724255372714411614485556876)⟩,⟨18418823303491636530871825143,18418823303491636533419577276⟩⟩,⟨⟨(-11522277932889587521282296759),(-11522277932889587521100894180)⟩,⟨18172026966804761009007918388,18172026966804761011510364831⟩⟩,⟨⟨(-11317437004640384560960318083),(-11317437004640384560783314933)⟩,⟨17917013072834107301087189656,17917013072834107303544148375⟩⟩]
noncomputable def column0_0_r4_13 : Fin 16 → CBox := ![⟨⟨(-11112050061373981234867641181),(-11112050061373981234694812041)⟩,⟨17657468274175708680188138932,17657468274175708682599517636⟩⟩,⟨⟨(-10903800151122990463651065824),(-10903800151122990463481131645)⟩,⟨17389744590802867492331704918,17389744590802867494699230085⟩⟩,⟨⟨(-10695130068233236241279021404),(-10695130068233236241114069677)⟩,⟨17117760676861643333563227728,17117760676861643335883269424⟩⟩,⟨⟨(-10483593810512908943043402188),(-10483593810512908942882680136)⟩,⟨16837640584592057544471825685,16837640584592057546745151928⟩⟩,⟨⟨(-10271769265286107331996434173),(-10271769265286107331840892203)⟩,⟨16553552364248146333670504541,16553552364248146335895232139⟩⟩,⟨⟨(-10057070909260472803985604891),(-10057070909260472803828420323)⟩,⟨16261373280708308076417602458,16261373280708308078604397432⟩⟩,⟨⟨(-9842222876484623690149307370),(-9842222876484623689996363264)⟩,⟨15965540530788261957833190143,15965540530788261959972333860⟩⟩,⟨⟨(-9624488142462866608491535330),(-9624488142462866608342900338)⟩,⟨15661663168693720854753090313,15661663168693720856844027495⟩⟩,⟨⟨(-9406749892287105448450722995),(-9406749892287105448306243454)⟩,⟨15354470110089328269489359728,15354470110089328271532038883⟩⟩,⟨⟨(-9186105809946619696263370702),(-9186105809946619696122375468)⟩,⟨15039277650619030656681196351,15039277650619030658676368362⟩⟩,⟨⟨(-8965612924336716944297360008),(-8965612924336716944160546690)⟩,⟨14721132404406360006771802045,14721132404406360008718165288⟩⟩,⟨⟨(-8742187647147554112927687220),(-8742187647147554112790698347)⟩,⟨14395029577880599341930888579,14395029577880599343835158679⟩⟩,⟨⟨(-8519078061542027632133447633),(-8519078061542027632001426426)⟩,⟨14066363614380330167983355379,14066363614380330169836883900⟩⟩,⟨⟨(-8293000649667702139909192669),(-8293000649667702139781628131)⟩,⟨13729775676425341994750786774,13729775676425341996554016661⟩⟩,⟨⟨(-8067414729134296309397478804),(-8067414729134296309274043651)⟩,⟨13391043274937594636539804206,13391043274937594638293195961⟩⟩,⟨⟨(-7838814889794311717522323031),(-7838814889794311717403567753)⟩,⟨13044414860743831215550721551,13044414860743831217252875495⟩⟩]
noncomputable def column0_0_r4_14 : Fin 16 → CBox := ![⟨⟨(-7610895553025613799993794186),(-7610895553025613799876298993)⟩,⟨12696092604806469773620907980,12696092604806469775277394841⟩⟩,⟨⟨(-7379903322321855092448216240),(-7379903322321855092335032707)⟩,⟨12339886435573950626240105820,12339886435573950627845444006⟩⟩,⟨⟨(-7149796232995450590223908561),(-7149796232995450590114575892)⟩,⟨11982472779424677451598508828,11982472779424677453153483367⟩⟩,⟨⟨(-6916541575480023268223320296),(-6916541575480023268119020103)⟩,⟨11617168181822501710371794804,11617168181822501711873903999⟩⟩,⟨⟨(-6684395430218605949061858605),(-6684395430218605948959325525)⟩,⟨11251183140674657520988159967,11251183140674657522442897710⟩⟩,⟨⟨(-6449007720194114033000118412),(-6449007720194114032901909281)⟩,⟨10877274318968929076677754508,10877274318968929078080347276⟩⟩,⟨⟨(-6214974678023852757594736310),(-6214974678023852757498984594)⟩,⟨10503259362946582408285795321,10503259362946582409639519948⟩⟩,⟨⟨(-5977582006447996121535663247),(-5977582006447996121444465977)⟩,⟨10121253328706587499599894021,10121253328706587500900640409⟩⟩,⟨⟨(-5741818330713242039227034695),(-5741818330713242039140118233)⟩,⟨9739771605523419721643905614,9739771605523419722892248549⟩⟩,⟨⟨(-5502546547528761706034679332),(-5502546547528761705950640777)⟩,⟨9350185610935281612202779377,9350185610935281613400573739⟩⟩,⟨⟨(-5265213576138587389237030433),(-5265213576138587389157556449)⟩,⟨8961822700298428807532176298,8961822700298428808676814463⟩⟩,⟨⟨(-5024184917995322593046149223),(-5024184917995322592969826566)⟩,⟨8565180917535639092670718913,8565180917535639093763962213⟩⟩,⟨⟨(-4785450558516348021828663502),(-4785450558516348021755454716)⟩,⟨8170546460019593084467581181,8170546460019593085509784540⟩⟩,⟨⟨(-4542781601919094067374177738),(-4542781601919094067305507896)⟩,⟨7767375458793477015965658681,7767375458793477016953744630⟩⟩,⟨⟨(-4302822699838685573537137465),(-4302822699838685573471893292)⟩,⟨7367106264961066708748787557,7367106264961066709685084928⟩⟩,⟨⟨(-4058621167164034576813855672),(-4058621167164034576752189907)⟩,⟨6957928472230496261474955112,6957928472230496262358443607⟩⟩]
noncomputable def column0_0_r4_15 : Fin 16 → CBox := ![⟨⟨(-3817627397948821483312469083),(-3817627397948821483254566088)⟩,⟨6552694241467626957994903644,6552694241467626958825743998⟩⟩,⟨⟨(-3571986906618049826291947312),(-3571986906618049826237983931)⟩,⟨6138017810170665216912364306,6138017810170665217689468657⟩⟩,⟨⟨(-3330167486215396474169756328),(-3330167486215396474119757745)⟩,⟨5728531704276193866865617856,5728531704276193867589602392⟩⟩,⟨⟨(-3083158362756607818416153897),(-3083158362756607818369669696)⟩,⟨5308833540397804544713285512,5308833540397804545383972013⟩⟩,⟨⟨(-2840754361792469275133374932),(-2840754361792469275090530138)⟩,⟨4895872438890964070015221518,4895872438890964070633184945⟩⟩,⟨⟨(-2592406288112938839156297101),(-2592406288112938839117294414)⟩,⟨4471567058204486103381338461,4471567058204486103945160075⟩⟩,⟨⟨(-2349715165212016044462159387),(-2349715165212016044427086308)⟩,⟨4056012956547657430411209038,4056012956547657430921770329⟩⟩,⟨⟨(-2099980978840482901196603398),(-2099980978840482901165109583)⟩,⟨3627388678185041823063491419,3627388678185041823520077631⟩⟩,⟨⟨(-1857411230393376142141328196),(-1857411230393376142113629862)⟩,⟨3210322231328053165027510312,3210322231328053165431052465⟩⟩,⟨⟨(-1606080516929194707874514870),(-1606080516929194707850675545)⟩,⟨2777390389894262929800628310,2777390389894262930149393658⟩⟩,⟨⟨(-1364294426607166605424695495),(-1364294426607166605404637937)⟩,⟨2360337035568339227378833461,2360337035568339227674753423⟩⟩,⟨⟨(-1110742379793587805544568437),(-1110742379793587805528361454)⟩,⟨1922395849439087974104637962,1922395849439087974345358615⟩⟩,⟨⟨(-871132832163727548689651365),(-871132832163727548677185017)⟩,⟨1508150541903205266167055568,1508150541903205266355407071⟩⟩,⟨⟨(-613314789282883314763260866),(-613314789282883314754638658)⟩,⟨1062042427970903184423289440,1062042427970903184555632423⟩⟩,⟨⟨(-380453151319111964411351249),(-380453151319111964406521959)⟩,⟨658908367719719655141464818,658908367719719655222656451⟩⟩,⟨⟨(-108088285328156058982599759),(-108088285328156058981540162)⟩,⟨187212639762263632437855504,187212639762263632460381448⟩⟩]
noncomputable def column0_0_r4 : Fin 16 → Fin 16 → CBox := ![column0_0_r4_0,column0_0_r4_1,column0_0_r4_2,column0_0_r4_3,column0_0_r4_4,column0_0_r4_5,column0_0_r4_6,column0_0_r4_7,column0_0_r4_8,column0_0_r4_9,column0_0_r4_10,column0_0_r4_11,column0_0_r4_12,column0_0_r4_13,column0_0_r4_14,column0_0_r4_15]
noncomputable def column0_0_r5_0 : Fin 16 → CBox := ![⟨⟨(-1017365712714798119321),(-1017365712714798119303)⟩,⟨0,0⟩⟩,⟨⟨(-32227844834901915228914),(-32227844834901915228293)⟩,⟨0,0⟩⟩,⟨⟨(-144307603078629676795440),(-144307603078629676792476)⟩,⟨0,0⟩⟩,⟨⟨(-401710817432016743329331),(-401710817432016743320991)⟩,⟨0,0⟩⟩,⟨⟨(-846618630911081865613070),(-846618630911081865595272)⟩,⟨0,0⟩⟩,⟨⟨(-1553203743542669652050032),(-1553203743542669652017226)⟩,⟨0,0⟩⟩,⟨⟨(-2553427679062347663274071),(-2553427679062347663219796)⟩,⟨0,0⟩⟩,⟨⟨(-3930825950684612502729165),(-3930825950684612502645361)⟩,⟨0,0⟩⟩,⟨⟨(-5707149034948221457831324),(-5707149034948221457709189)⟩,⟨0,0⟩⟩,⟨⟨(-7974992912616157788973303),(-7974992912616157788803222)⟩,⟨0,0⟩⟩,⟨⟨(-10745843359115808218419703),(-10745843359115808218189282)⟩,⟨0,0⟩⟩,⟨⟨(-14121091280701553281758774),(-14121091280701553281455476)⟩,⟨0,0⟩⟩,⟨⟨(-18101889125021378555186890),(-18101889125021378554798218)⟩,⟨0,0⟩⟩,⟨⟨(-22798164690230290672242914),(-22798164690230290671754863)⟩,⟨0,0⟩⟩,⟨⟨(-28200671625299007329227057),(-28200671625299007328620746)⟩,⟨0,0⟩⟩,⟨⟨(-34427613720176448927468864),(-34427613720176448926726625)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_1 : Fin 16 → CBox := ![⟨⟨(-41459290719596024022572080),(-41459290719596024021677183)⟩,⟨0,0⟩⟩,⟨⟨(-49421914614835276705674313),(-49421914614835276704609058)⟩,⟨0,0⟩⟩,⟨⟨(-58285289887787186846646188),(-58285289887787186845392655)⟩,⟨0,0⟩⟩,⟨⟨(-68183360397692089973599004),(-68183360397692089972120169)⟩,⟨0,0⟩⟩,⟨⟨(-79075409598275565814789512),(-79075409598275565813082958)⟩,⟨0,0⟩⟩,⟨⟨(-91102827691590655631504501),(-91102827691590655629547156)⟩,⟨0,0⟩⟩,⟨⟨(-104214368082311430485667936),(-104214368082311430483410322)⟩,⟨0,0⟩⟩,⟨⟨(-118558572418822139901809339),(-118558572418822139899256927)⟩,⟨0,0⟩⟩,⟨⟨(-134073672582852005913933433),(-134073672582852005911031098)⟩,⟨0,0⟩⟩,⟨⟨(-150915057458186184577820425),(-150915057458186184574530728)⟩,⟨0,0⟩⟩,⟨⟨(-169010464087999568987596133),(-169010464087999568983942109)⟩,⟨0,0⟩⟩,⟨⟨(-188521815248313382696613204),(-188521815248313382692516281)⟩,⟨0,0⟩⟩,⟨⟨(-209366398483646597106911142),(-209366398483646597102415613)⟩,⟨0,0⟩⟩,⟨⟨(-231712348237249836308951574),(-231712348237249836303926834)⟩,⟨0,0⟩⟩,⟨⟨(-255466566973823129190432188),(-255466566973823129184880861)⟩,⟨0,0⟩⟩,⟨⟨(-280803069984181516268335015),(-280803069984181516262204349)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_2 : Fin 16 → CBox := ![⟨⟨(-307618458522706084057722309),(-307618458522706084051094961)⟩,⟨0,0⟩⟩,⟨⟨(-336092289619148268644092817),(-336092289619148268636800808)⟩,⟨0,0⟩⟩,⟨⟨(-366110966970354771076915514),(-366110966970354771068942300)⟩,⟨0,0⟩⟩,⟨⟨(-397859242260386786518384314),(-397859242260386786509673275)⟩,⟨0,0⟩⟩,⟨⟨(-431213445365565143548508820),(-431213445365565143538993191)⟩,⟨0,0⟩⟩,⟨⟨(-466363167876582221842856889),(-466363167876582221832755987)⟩,⟨0,0⟩⟩,⟨⟨(-503174809944199807321989869),(-503174809944199807311046913)⟩,⟨0,0⟩⟩,⟨⟨(-541842440962969024135391917),(-541842440962969024123601326)⟩,⟨0,0⟩⟩,⟨⟨(-582222696060299641887781073),(-582222696060299641875063038)⟩,⟨0,0⟩⟩,⟨⟨(-624513753276140037131427559),(-624513753276140037117724339)⟩,⟨0,0⟩⟩,⟨⟨(-668562668250543284525315132),(-668562668250543284510585430)⟩,⟨0,0⟩⟩,⟨⟨(-714571351742874040395573774),(-714571351742874040380176524)⟩,⟨0,0⟩⟩,⟨⟨(-762377486480516795387991724),(-762377486480516795371421312)⟩,⟨0,0⟩⟩,⟨⟨(-812186333523575931107597971),(-812186333523575931089868108)⟩,⟨0,0⟩⟩,⟨⟨(-863826430484116377594998124),(-863826430484116377576001202)⟩,⟨0,0⟩⟩,⟨⟨(-917506000071359153558566515),(-917506000071359153538415772)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_3 : Fin 16 → CBox := ![⟨⟨(-973044683965568815881872493),(-973044683965568815860418425)⟩,⟨0,0⟩⟩,⟨⟨(-1030653271883720175211179501),(-1030653271883720175188345611)⟩,⟨0,0⟩⟩,⟨⟨(-1090142780287363173246301208),(-1090142780287363173222021331)⟩,⟨0,0⟩⟩,⟨⟨(-1151726165495505753605907759),(-1151726165495505753581091878)⟩,⟨0,0⟩⟩,⟨⟨(-1215206111117198395355499826),(-1215206111117198395329092959)⟩,⟨0,0⟩⟩,⟨⟨(-1280797334109812439666899848),(-1280797334109812439638929848)⟩,⟨0,0⟩⟩,⟨⟨(-1348294499353228944367812267),(-1348294499353228944338240409)⟩,⟨0,0⟩⟩,⟨⟨(-1417913673107950989731131974),(-1417913673107950989699949813)⟩,⟨0,0⟩⟩,⟨⟨(-1489441837489806940281661168),(-1489441837489806940248755484)⟩,⟨0,0⟩⟩,⟨⟨(-1563095991521031544081405797),(-1563095991521031544047009336)⟩,⟨0,0⟩⟩,⟨⟨(-1638655792425954715313844930),(-1638655792425954715277632927)⟩,⟨0,0⟩⟩,⟨⟨(-1716338750384461640060584209),(-1716338750384461640022625884)⟩,⟨0,0⟩⟩,⟨⟨(-1795917577556343213068135676),(-1795917577556343213028332389)⟩,⟨0,0⟩⟩,⟨⟨(-1877609868733088065836084692),(-1877609868733088065794393165)⟩,⟨0,0⟩⟩,⟨⟨(-1961181792819992281960842248),(-1961181792819992281917188640)⟩,⟨0,0⟩⟩,⟨⟨(-2046850597829250582893494965),(-2046850597829250582847841239)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_4 : Fin 16 → CBox := ![⟨⟨(-2134376333215646664597672115),(-2134376333215646664552247059)⟩,⟨0,0⟩⟩,⟨⟨(-2223975464049050681638407685),(-2223975464049050681590566318)⟩,⟨0,0⟩⟩,⟨⟨(-2315402366125218526104187284),(-2315402366125218526053960833)⟩,⟨0,0⟩⟩,⟨⟨(-2408872280684075508343235146),(-2408872280684075508290648207)⟩,⟨0,0⟩⟩,⟨⟨(-2504134377618229003904632930),(-2504134377618229003849667590)⟩,⟨0,0⟩⟩,⟨⟨(-2601402228747062345458206934),(-2601402228747062345400705091)⟩,⟨0,0⟩⟩,⟨⟨(-2700420287741234993809296048),(-2700420287741234993749471276)⟩,⟨0,0⟩⟩,⟨⟨(-2801400006700950695991410538),(-2801400006700950695929017744)⟩,⟨0,0⟩⟩,⟨⟨(-2904081634627201915039832444),(-2904081634627201914974773042)⟩,⟨0,0⟩⟩,⟨⟨(-3008674048861856004873369378),(-3008674048861856004806436930)⟩,⟨0,0⟩⟩,⟨⟨(-3114913827091087448855089391),(-3114913827091087448785337097)⟩,⟨0,0⟩⟩,⟨⟨(-3223006812058119979807468030),(-3223006812058119979734993278)⟩,⟨0,0⟩⟩,⟨⟨(-3332686465209943392520001300),(-3332686465209943392444665021)⟩,⟨0,0⟩⟩,⟨⟨(-3444155129960154742195319605),(-3444155129960154742117415557)⟩,⟨0,0⟩⟩,⟨⟨(-3557143728219029242853691824),(-3557143728219029242772799972)⟩,⟨0,0⟩⟩,⟨⟨(-3671850634329706810257738954),(-3671850634329706810174027533)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_5 : Fin 16 → CBox := ![⟨⟨(-3788004828890165632244548911),(-3788004828890165632157877215)⟩,⟨0,0⟩⟩,⟨⟨(-3905800242272824151793590144),(-3905800242272824151703900678)⟩,⟨0,0⟩⟩,⟨⟨(-4024964533395238303038525162),(-4024964533395238302945673287)⟩,⟨0,0⟩⟩,⟨⟨(-4145686708418613028898361495),(-4145686708418613028802317316)⟩,⟨0,0⟩⟩,⟨⟨(-4267693745496789285283597948),(-4267693745496789285184289296)⟩,⟨0,0⟩⟩,⟨⟨(-4391169240786213742395516085),(-4391169240786213742300525619)⟩,⟨0,0⟩⟩,⟨⟨(-4515840153749391089816802117),(-4515840153749391089718170409)⟩,⟨0,0⟩⟩,⟨⟨(-4641884178945692238598728609),(-4641884178945692238496580528)⟩,⟨0,0⟩⟩,⟨⟨(-4769028940240375246158751690),(-4769028940240375246053197123)⟩,⟨0,0⟩⟩,⟨⟨(-4897445732925117418903482392),(-4897445732925117418794469729)⟩,⟨0,0⟩⟩,⟨⟨(-5026863549246854131609615911),(-5026863549246854131497327942)⟩,⟨0,0⟩⟩,⟨⟨(-5157446781166343516634854923),(-5157446781166343516519274895)⟩,⟨0,0⟩⟩,⟨⟨(-5288926514038202104364738897),(-5288926514038202104245562827)⟩,⟨0,0⟩⟩,⟨⟨(-5421459725686305869888716221),(-5421459725686305869766323961)⟩,⟨0,0⟩⟩,⟨⟨(-5554780339909606553422151517),(-5554780339909606553296256534)⟩,⟨0,0⟩⟩,⟨⟨(-5689037402459319915583889545),(-5689037402459319915454341963)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_6 : Fin 16 → CBox := ![⟨⟨(-5823968441393309567794879179),(-5823968441393309567662689457)⟩,⟨0,0⟩⟩,⟨⟨(-5959714044899289793790667047),(-5959714044899289793654560129)⟩,⟨0,0⟩⟩,⟨⟨(-6096016131460073494702761775),(-6096016131460073494563375495)⟩,⟨0,0⟩⟩,⟨⟨(-6233006298189215735549270065),(-6233006298189215735405908859)⟩,⟨0,0⟩⟩,⟨⟨(-6370431660394543908636768498),(-6370431660394543908489805655)⟩,⟨0,0⟩⟩,⟨⟨(-6508414282079257382315896408),(-6508414282079257382165064201)⟩,⟨0,0⟩⟩,⟨⟨(-6646707301904864093262554284),(-6646707301904864093111459636)⟩,⟨0,0⟩⟩,⟨⟨(-6785422699654169368833796417),(-6785422699654169368678504840)⟩,⟨0,0⟩⟩,⟨⟨(-6924320483909415370326528512),(-6924320483909415370167419608)⟩,⟨0,0⟩⟩,⟨⟨(-7063501989456468219727412243),(-7063501989456468219564618811)⟩,⟨0,0⟩⟩,⟨⟨(-7202734961332202778027832648),(-7202734961332202777861146291)⟩,⟨0,0⟩⟩,⟨⟨(-7342109518243493791441410473),(-7342109518243493791271216656)⟩,⟨0,0⟩⟩,⟨⟨(-7481402028133446261824044022),(-7481402028133446261650156780)⟩,⟨0,0⟩⟩,⟨⟨(-7620690811554856993468210426),(-7620690811554856993290286200)⟩,⟨0,0⟩⟩,⟨⟨(-7759761765703628868882084470),(-7759761765703628868702129542)⟩,⟨0,0⟩⟩,⟨⟨(-7898680819171865498412019786),(-7898680819171865498228224425)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_7 : Fin 16 → CBox := ![⟨⟨(-8037244324657834614173073787),(-8037244324657834613985721855)⟩,⟨0,0⟩⟩,⟨⟨(-8175505212462621448394886328),(-8175505212462621448203654310)⟩,⟨0,0⟩⟩,⟨⟨(-8313271236982902320521847138),(-8313271236982902320327917417)⟩,⟨0,0⟩⟩,⟨⟨(-8450581710525803771719724974),(-8450581710525803771522137350)⟩,⟨0,0⟩⟩,⟨⟨(-8587256755412933328522542717),(-8587256755412933328322081758)⟩,⟨0,0⟩⟩,⟨⟨(-8723321431972879243771984286),(-8723321431972879243567797535)⟩,⟨0,0⟩⟩,⟨⟨(-8858609216839208424585827262),(-8858609216839208424378554559)⟩,⟨0,0⟩⟩,⟨⟨(-8993130269122809606452355642),(-8993130269122809606241944244)⟩,⟨0,0⟩⟩,⟨⟨(-9126732426498762492224708064),(-9126732426498762492011213200)⟩,⟨0,0⟩⟩,⟨⟨(-9259410281325397355109353318),(-9259410281325397354892590610)⟩,⟨0,0⟩⟩,⟨⟨(-9391027059631885636736338293),(-9391027059631885636516693161)⟩,⟨0,0⟩⟩,⟨⟨(-9521561104079381981171483090),(-9521561104079381980948835355)⟩,⟨0,0⟩⟩,⟨⟨(-9650892077252799425737360020),(-9650892077252799425512109529)⟩,⟨0,0⟩⟩,⟨⟨(-9778981370569384262771131863),(-9778981370569384262543318164)⟩,⟨0,0⟩⟩,⟨⟨(-9905726152639809844841595839),(-9905726152639809844611577405)⟩,⟨0,0⟩⟩,⟨⟨(-10031070142211902033390017148),(-10031070142211902033158120063)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_8 : Fin 16 → CBox := ![⟨⟨(-10154929105121458594545909382),(-10154929105121458594311183409)⟩,⟨0,0⟩⟩,⟨⟨(-10277228344774870551840715881),(-10277228344774870551601972953)⟩,⟨0,0⟩⟩,⟨⟨(-10397903337713655822354089057),(-10397903337713655822111769712)⟩,⟨0,0⟩⟩,⟨⟨(-10516860206617878171184815819),(-10516860206617878170939129804)⟩,⟨0,0⟩⟩,⟨⟨(-10634055275149534856348591337),(-10634055275149534856099760587)⟩,⟨0,0⟩⟩,⟨⟨(-10749374695591017525606162680),(-10749374695591017525354437800)⟩,⟨0,0⟩⟩,⟨⟨(-10862796798838857612878879168),(-10862796798838857612624280982)⟩,⟨0,0⟩⟩,⟨⟨(-10974186951129577912947446620),(-10974186951129577912690290769)⟩,⟨0,0⟩⟩,⟨⟨(-11083546675297232713664712919),(-11083546675297232713405015370)⟩,⟨0,0⟩⟩,⟨⟨(-11190719708089349790947878441),(-11190719708089349790685514600)⟩,⟨0,0⟩⟩,⟨⟨(-11295731974597181555616494500),(-11295731974597181555351579078)⟩,⟨0,0⟩⟩,⟨⟨(-11398404708883201001624781067),(-11398404708883201001358029071)⟩,⟨0,0⟩⟩,⟨⟨(-11498789475413175212430386109),(-11498789475413175212160916007)⟩,⟨0,0⟩⟩,⟨⟨(-11596684100503760017162865871),(-11596684100503760016891576827)⟩,⟨0,0⟩⟩,⟨⟨(-11692167053261121764034596716),(-11692167053261121763760350055)⟩,⟨0,0⟩⟩,⟨⟨(-11785011813049447607061004192),(-11785011813049447606785376106)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_9 : Fin 16 → CBox := ![⟨⟨(-11875325048569344302467964378),(-11875325048569344302190796702)⟩,⟨0,0⟩⟩,⟨⟨(-11962854916411658334027920822),(-11962854916411658333749494545)⟩,⟨0,0⟩⟩,⟨⟨(-12047737611262769688533950049),(-12047737611262769688251674825)⟩,⟨0,0⟩⟩,⟨⟨(-12129694951829510850662619250),(-12129694951829510850379541840)⟩,⟨0,0⟩⟩,⟨⟨(-12208894018594742990120525336),(-12208894018594742989836425735)⟩,⟨0,0⟩⟩,⟨⟨(-12285029235075145120531667071),(-12285029235075145120246111703)⟩,⟨0,0⟩⟩,⟨⟨(-12358299963021469189338958095),(-12358299963021469189052889147)⟩,⟨0,0⟩⟩,⟨⟨(-12428372128096910062098259099),(-12428372128096910061811266584)⟩,⟨0,0⟩⟩,⟨⟨(-12495478806982420229119839057),(-12495478806982420228832533987)⟩,⟨0,0⟩⟩,⟨⟨(-12559256276019802220273678557),(-12559256276019802219986680391)⟩,⟨0,0⟩⟩,⟨⟨(-12619972801525971473577185392),(-12619972801525971473283229869)⟩,⟨0,0⟩⟩,⟨⟨(-12677233806482011586082811773),(-12677233806482011585788699835)⟩,⟨0,0⟩⟩,⟨⟨(-12731344265802869005029955834),(-12731344265802869004735542569)⟩,⟨0,0⟩⟩,⟨⟨(-12781877488373212780603164274),(-12781877488373212780309150670)⟩,⟨0,0⟩⟩,⟨⟨(-12829176724540682363598314845),(-12829176724540682363303581764)⟩,⟨0,0⟩⟩,⟨⟨(-12872781847134098502151407110),(-12872781847134098501857318123)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_10 : Fin 16 → CBox := ![⟨⟨(-12913076000709954107969581428),(-12913076000709954107673712042)⟩,⟨0,0⟩⟩,⟨⟨(-12949564233877359603717537120),(-12949564233877359603422059547)⟩,⟨0,0⟩⟩,⟨⟨(-12982671260697089639132383026),(-12982671260697089638837321395)⟩,⟨0,0⟩⟩,⟨⟨(-13011865845697627167598253108),(-13011865845697627167302919496)⟩,⟨0,0⟩⟩,⟨⟨(-13037616009409894492605247238),(-13037616009409894492311008143)⟩,⟨0,0⟩⟩,⟨⟨(-13059352694651544113878765415),(-13059352694651544113584826138)⟩,⟨0,0⟩⟩,⟨⟨(-13077589032858803753432312078),(-13077589032858803753139009388)⟩,⟨0,0⟩⟩,⟨⟨(-13091716523008848063254759055),(-13091716523008848062962626732)⟩,⟨0,0⟩⟩,⟨⟨(-13102295285879987921073018582),(-13102295285879987920782417958)⟩,⟨0,0⟩⟩,⟨⟨(-13108675662500827682639679242),(-13108675662500827682350935059)⟩,⟨0,0⟩⟩,⟨⟨(-13111466722795377664189831159),(-13111466722795377663903789173)⟩,⟨0,0⟩⟩,⟨⟨(-13109975835423449524316631941),(-13109975835423449524008995398)⟩,⟨0,0⟩⟩,⟨⟨(-13104863068938931647860809977),(-13104863068938931647554720140)⟩,⟨0,0⟩⟩,⟨⟨(-13095390895588513062476089290),(-13095390895588513062171352192)⟩,⟨0,0⟩⟩,⟨⟨(-13082272531117872668679494720),(-13082272531117872668376470803)⟩,⟨0,0⟩⟩,⟨⟨(-13064723507257033417615332703),(-13064723507257033417313640504)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_11 : Fin 16 → CBox := ![⟨⟨(-13043512445221825672293550996),(-13043512445221825671993527441)⟩,⟨0,0⟩⟩,⟨⟨(-13017805760334312460236474248),(-13017805760334312459937638647)⟩,⟨0,0⟩⟩,⟨⟨(-12988429859341489300391413932),(-12988429859341489300094855018)⟩,⟨0,0⟩⟩,⟨⟨(-12954499720255460280434227424),(-12954499720255460280138474253)⟩,⟨0,0⟩⟩,⟨⟨(-12916902050911340022354386450),(-12916902050911340022061108882)⟩,⟨0,0⟩⟩,⟨⟨(-12874697911143072120207268295),(-12874697911143072119916008142)⟩,⟨0,0⟩⟩,⟨⟨(-12828836976547584762616598180),(-12828836976547584762328281186)⟩,⟨0,0⟩⟩,⟨⟨(-12778323730974931498293098503),(-12778323730974931498003775809)⟩,⟨0,0⟩⟩,⟨⟨(-12724173653412829158330846765),(-12724173653412829158044517143)⟩,⟨0,0⟩⟩,⟨⟨(-12665331797658554989585612343),(-12665331797658554989301961746)⟩,⟨0,0⟩⟩,⟨⟨(-12602882471102409488731780035),(-12602882471102409488450181869)⟩,⟨0,0⟩⟩,⟨⟨(-12535708225070645789987568409),(-12535708225070645789709267745)⟩,⟨0,0⟩⟩,⟨⟨(-12464965433213760035943659374),(-12464965433213760035668504494)⟩,⟨0,0⟩⟩,⟨⟨(-12389470828282574153883022678),(-12389470828282574153611111885)⟩,⟨0,0⟩⟩,⟨⟨(-12310456327929295114474666028),(-12310456327929295114206742402)⟩,⟨0,0⟩⟩,⟨⟨(-12226669257357300083737122331),(-12226669257357300083473691703)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_12 : Fin 16 → CBox := ![⟨⟨(-12139420827114858741945869610),(-12139420827114858741672024818)⟩,⟨0,0⟩⟩,⟨⟨(-12047385059268084753821052791),(-12047385059268084753549705776)⟩,⟨0,0⟩⟩,⟨⟨(-11951956513609678103196024092),(-11951956513609678102927504996)⟩,⟨0,0⟩⟩,⟨⟨(-11851731667654209173370624215),(-11851731667654209173104723961)⟩,⟨0,0⟩⟩,⟨⟨(-11748192836559880533797895581),(-11748192836559880533534963397)⟩,⟨0,0⟩⟩,⟨⟨(-11639854320292927855002678655),(-11639854320292927854742253311)⟩,⟨0,0⟩⟩,⟨⟨(-11528290994826055290661304981),(-11528290994826055290404482175)⟩,⟨0,0⟩⟩,⟨⟨(-11411929904329072428805776649),(-11411929904329072428550435466)⟩,⟨0,0⟩⟩,⟨⟨(-11292443748676301659613321193),(-11292443748676301659361899622)⟩,⟨0,0⟩⟩,⟨⟨(-11168166729462903620348632239),(-11168166729462903620100524422)⟩,⟨0,0⟩⟩,⟨⟨(-11040875160160211469309145351),(-11040875160160211469064944779)⟩,⟨0,0⟩⟩,⟨⟨(-10908804229451485828875253413),(-10908804229451485828635042582)⟩,⟨0,0⟩⟩,⟨⟨(-10773840262747186152540062408),(-10773840262747186152304890678)⟩,⟨0,0⟩⟩,⟨⟨(-10634112592427048441472364715),(-10634112592427048441232427579)⟩,⟨0,0⟩⟩,⟨⟨(-10491624661005867346117308060),(-10491624661005867345881851139)⟩,⟨0,0⟩⟩,⟨⟨(-10344392320674815745123718853),(-10344392320674815744892571381)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_13 : Fin 16 → CBox := ![⟨⟨(-10194544061302622081353349131),(-10194544061302622081126531551)⟩,⟨0,0⟩⟩,⟨⟨(-10039973720638874086099417068),(-10039973720638874085875656535)⟩,⟨0,0⟩⟩,⟨⟨(-9882943734709660310213800777),(-9882943734709660309995172919)⟩,⟨0,0⟩⟩,⟨⟨(-9721216324032392147696855621),(-9721216324032392147482640307)⟩,⟨0,0⟩⟩,⟨⟨(-9557197913543233291641305592),(-9557197913543233291432583248)⟩,⟨0,0⟩⟩,⟨⟨(-9388508241009929519499797078),(-9388508241009929519290131775)⟩,⟨0,0⟩⟩,⟨⟨(-9217709123208483653056406661),(-9217709123208483652851416528)⟩,⟨0,0⟩⟩,⟨⟨(-9042265446402566966641338117),(-9042265446402566966441064048)⟩,⟨0,0⟩⟩,⟨⟨(-8864907451324136424351902989),(-8864907451324136424156396412)⟩,⟨0,0⟩⟩,⟨⟨(-8682931000002419888977006228),(-8682931000002419888785551411)⟩,⟨0,0⟩⟩,⟨⟨(-8499249756460134722489144291),(-8499249756460134722302529873)⟩,⟨0,0⟩⟩,⟨⟨(-8310974201781988969412869924),(-8310974201781988969226933084)⟩,⟨0,0⟩⟩,⟨⟨(-8121218819281640845647749096),(-8121218819281640845467536550)⟩,⟨0,0⟩⟩,⟨⟨(-7926889682697347368864011650),(-7926889682697347368688977782)⟩,⟨0,0⟩⟩,⟨⟨(-7731322439515148040784136865),(-7731322439515148040614086854)⟩,⟨0,0⟩⟩,⟨⟨(-7531196431271605633494399164),(-7531196431271605633329845737)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_14 : Fin 16 → CBox := ![⟨⟨(-7330092483041432283754248319),(-7330092483041432283592065085)⟩,⟨0,0⟩⟩,⟨⟨(-7124436755348031963285621370),(-7124436755348031963128670860)⟩,⟨0,0⟩⟩,⟨⟨(-6918083884758200753941816049),(-6918083884758200753789755284)⟩,⟨0,0⟩⟩,⟨⟨(-6707175176996376671142317200),(-6707175176996376670996279692)⟩,⟨0,0⟩⟩,⟨⟨(-6495873614970292566390161081),(-6495873614970292566247107465)⟩,⟨0,0⟩⟩,⟨⟨(-6279997256106114464036489326),(-6279997256106114463898854120)⟩,⟨0,0⟩⟩,⟨⟨(-6064059620565666573039914267),(-6064059620565666572905962720)⟩,⟨0,0⟩⟩,⟨⟨(-5843508333865144115643782304),(-5843508333865144115515552720)⟩,⟨0,0⟩⟩,⟨⟨(-5623259758294419899346294264),(-5623259758294419899223639395)⟩,⟨0,0⟩⟩,⟨⟨(-5398332179446450275569138937),(-5398332179446450275450636815)⟩,⟨0,0⟩⟩,⟨⟨(-5174110748446996733624699071),(-5174110748446996733512070928)⟩,⟨0,0⟩⟩,⟨⟨(-4945109508397047027249596088),(-4945109508397047027141453471)⟩,⟨0,0⟩⟩,⟨⟨(-4717267198118655931872340776),(-4717267198118655931768730310)⟩,⟨0,0⟩⟩,⟨⟨(-4484496312031306880543877255),(-4484496312031306880446178299)⟩,⟨0,0⟩⟩,⟨⟨(-4253400785223850296846872977),(-4253400785223850296754034564)⟩,⟨0,0⟩⟩,⟨⟨(-4017161876444438552805769194),(-4017161876444438552717949888)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5_15 : Fin 16 → CBox := ![⟨⟨(-3783199784228645034398544459),(-3783199784228645034315995570)⟩,⟨0,0⟩⟩,⟨⟨(-3543786234992750818975348432),(-3543786234992750818898224426)⟩,⟨0,0⟩⟩,⟨⟨(-3307369321525166183509229142),(-3307369321525166183437580882)⟩,⟨0,0⟩⟩,⟨⟨(-3065056473631586439871774522),(-3065056473631586439805173728)⟩,⟨0,0⟩⟩,⟨⟨(-2826633270511767721861515268),(-2826633270511767721800116826)⟩,⟨0,0⟩⟩,⟨⟨(-2581660444753823030946877483),(-2581660444753823030890889768)⟩,⟨0,0⟩⟩,⟨⟨(-2341740172299399886681302029),(-2341740172299399886630810980)⟩,⟨0,0⟩⟩,⟨⟨(-2094273829805534679745997692),(-2094273829805534679700689844)⟩,⟨0,0⟩⟩,⟨⟨(-1853480404442691529644948805),(-1853480404442691529605036860)⟩,⟨0,0⟩⟩,⟨⟨(-1603527089250132360216709753),(-1603527089250132360182288253)⟩,⟨0,0⟩⟩,⟨⟨(-1362741222863623935777266407),(-1362741222863623935748216507)⟩,⟨0,0⟩⟩,⟨⟨(-1109895761162676723682702291),(-1109895761162676723659163666)⟩,⟨0,0⟩⟩,⟨⟨(-870731121346295531949241768),(-870731121346295531931032395)⟩,⟨0,0⟩⟩,⟨⟨(-613170481679804685088512483),(-613170481679804685075843434)⟩,⟨0,0⟩⟩,⟨⟨(-380420923474277062497385139),(-380420923474277062490047351)⟩,⟨0,0⟩⟩,⟨⟨(-108087267962443344184837671),(-108087267962443344183065187)⟩,⟨0,0⟩⟩]
noncomputable def column0_0_r5 : Fin 16 → Fin 16 → CBox := ![column0_0_r5_0,column0_0_r5_1,column0_0_r5_2,column0_0_r5_3,column0_0_r5_4,column0_0_r5_5,column0_0_r5_6,column0_0_r5_7,column0_0_r5_8,column0_0_r5_9,column0_0_r5_10,column0_0_r5_11,column0_0_r5_12,column0_0_r5_13,column0_0_r5_14,column0_0_r5_15]
noncomputable def column0_0 : Fin 6 → Fin 16 → Fin 16 → CBox := ![column0_0_r0,column0_0_r1,column0_0_r2,column0_0_r3,column0_0_r4,column0_0_r5]
noncomputable def column0_1_r0_0 : Fin 16 → CBox := ![⟨⟨(-536329754622069946055195813),(-536329754622069946037194987)⟩,⟨(-516083547009096694060614982),(-516083547009096694057198524)⟩⟩,⟨⟨(-1887793341088553155446880160),(-1887793341088553155378063613)⟩,⟨(-1816529989419765287734937456),(-1816529989419765287717661492)⟩⟩,⟨⟨(-3043243487890630820824762057),(-3043243487890630820709671808)⟩,⟨(-2928362411572052199892260607),(-2928362411572052199860413868)⟩⟩,⟨⟨(-4322526319102367440630104977),(-4322526319102367440465544606)⟩,⟨(-4159352889854990063696727991),(-4159352889854990063650445197)⟩⟩,⟨⟨(-5511459324147942579986754002),(-5511459324147942579775383806)⟩,⟨(-5303404207374145887011630210),(-5303404207374145886951128831)⟩⟩,⟨⟨(-6769574453262926753952261586),(-6769574453262926753691892283)⟩,⟨(-6514026054817607366941342927),(-6514026054817607366866309934)⟩⟩,⟨⟨(-7969307376213303340133165057),(-7969307376213303339825525225)⟩,⟨(-7668469598186034814264267358),(-7668469598186034814174852464)⟩⟩,⟨⟨(-9216400337971305960888228836),(-9216400337971305960531809935)⟩,⟨(-8868485360145152284717966999),(-8868485360145152284613946464)⟩⟩,⟨⟨(-10420021741238073901778753196),(-10420021741238073901374903331)⟩,⟨(-10026670595442591581713583048),(-10026670595442591581595127046)⟩⟩,⟨⟨(-11659192799329569796510885923),(-11659192799329569796059833298)⟩,⟨(-11219063502044455816169433770),(-11219063502044455816037683548)⟩⟩,⟨⟨(-12863416457788331101576610517),(-12863416457788331101077447083)⟩,⟨(-12377828257670592144088338098),(-12377828257670592143941513841)⟩⟩,⟨⟨(-14095709680065119182972449216),(-14095709680065119182424942221)⟩,⟨(-13563602963674017036776548538),(-13563602963674017036615154012)⟩⟩,⟨⟨(-15298508650941552845630333349),(-15298508650941552845036189363)⟩,⟨(-14720996813034873395591659908),(-14720996813034873395416572593)⟩⟩,⟨⟨(-16524158055702303954067411539),(-16524158055702303953426708000)⟩,⟨(-15900378502652747126400926080),(-15900378502652747126212812910)⟩⟩,⟨⟨(-17724056361181499483814182569),(-17724056361181499483125296384)⟩,⟨(-17054981185433729370571370137),(-17054981185433729370368001668)⟩⟩,⟨⟨(-18942914667987845094823913273),(-18942914667987845094086518914)⟩,⟨(-18227828137998154550020369747),(-18227828137998154549801924296)⟩⟩]
noncomputable def column0_1_r0_1 : Fin 16 → CBox := ![⟨⟨(-20138716125252464465636544887),(-20138716125252464464852067671)⟩,⟨(-19378488626746612489096907573),(-19378488626746612488864158882)⟩⟩,⟨⟨(-21350434376680880407104511624),(-21350434376680880406273488171)⟩,⟨(-20544465057820243452158183025),(-20544465057820243451912060114)⟩⟩,⟨⟨(-22541100864556438565584475368),(-22541100864556438564708163749)⟩,⟨(-21690184419970276426078355164),(-21690184419970276425819522827)⟩⟩,⟨⟨(-23745214534701743939296977839),(-23745214534701743938369534520)⟩,⟨(-22848843339292443595823170274),(-22848843339292443595546354198)⟩⟩,⟨⟨(-24929804891098692667014519638),(-24929804891098692666043479656)⟩,⟨(-23988715941201132046954245460),(-23988715941201132046666190077)⟩⟩,⟨⟨(-26125779465830798798399375439),(-26125779465830798797384282444)⟩,⟨(-25139543012310348165201504618),(-25139543012310348164902065951)⟩⟩,⟨⟨(-27303416190504248021624539702),(-27303416190504248020558816942)⟩,⟨(-26272724478973356682546472239),(-26272724478973356682228846381)⟩⟩,⟨⟨(-28490673221862566553249567413),(-28490673221862566552141355467)⟩,⟨(-27415163090060025285632028068),(-27415163090060025285304297709)⟩⟩,⟨⟨(-29660523164173378280824280942),(-29660523164173378279667032268)⟩,⟨(-28540851721901050822607348422),(-28540851721901050822262761892)⟩⟩,⟨⟨(-30838456118783685884717469114),(-30838456118783685883509633873)⟩,⟨(-29674318235953704693155370567),(-29674318235953704692792646094)⟩⟩,⟨⟨(-31999718726471072330800252651),(-31999718726471072329552632317)⟩,⟨(-30791743701200636930357765413),(-30791743701200636929986864525)⟩⟩,⟨⟨(-33167703141944086271752816216),(-33167703141944086270455989412)⟩,⟨(-31915637229005024094955224892),(-31915637229005024094567256132)⟩⟩,⟨⟨(-34319603042534723127695399920),(-34319603042534723126362435725)⟩,⟨(-33024053425147536339850786898),(-33024053425147536339457908990)⟩⟩,⟨⟨(-35477003336654443686195981296),(-35477003336654443684810546426)⟩,⟨(-34137762377431157503618652492),(-34137762377431157503205291328)⟩⟩,⟨⟨(-36618785523137895750346176208),(-36618785523137895748914504857)⟩,⟨(-35236442798634725059103185713),(-35236442798634725058674935234)⟩⟩,⟨⟨(-37764959745782167173247791561),(-37764959745782167171767492929)⟩,⟨(-36339349458604525326671467925),(-36339349458604525326226141451)⟩⟩]
noncomputable def column0_1_r0_2 : Fin 16 → CBox := ![⟨⟨(-38895886391455750092010672385),(-38895886391455750090497250542)⟩,⟨(-37427584130793464683540494601),(-37427584130793464683092615623)⟩⟩,⟨⟨(-40030189663707965554003518417),(-40030189663707965552439924268)⟩,⟨(-38519067963422614613546822131),(-38519067963422614613080072692)⟩⟩,⟨⟨(-41149537991221482707985011583),(-41149537991221482706374331971)⟩,⟨(-39596161393767425467437586120),(-39596161393767425466954548815)⟩⟩,⟨⟨(-42271325079137887374608309479),(-42271325079137887372948862495)⟩,⟨(-40675601522404063164005546779),(-40675601522404063163504666417)⟩⟩,⟨⟨(-43378385931647065403971604445),(-43378385931647065402261204427)⟩,⟨(-41740871324413180698551277289),(-41740871324413180698030068925)⟩⟩,⟨⟨(-44487013233185145102336874035),(-44487013233185145100601004227)⟩,⟨(-42807648442703145243876167110),(-42807648442703145243359192619)⟩⟩,⟨⟨(-45581090124830186185157187920),(-45581090124830186183374572440)⟩,⟨(-43860424422545501058347671712),(-43860424422545501057814081133)⟩⟩,⟨⟨(-46675917248613400674147712577),(-46675917248613400672321795103)⟩,⟨(-44913922313599405413758795382),(-44913922313599405413211921845)⟩⟩,⟨⟨(-47756325749257686644692101436),(-47756325749257686642819894368)⟩,⟨(-45953545878068969524282565434),(-45953545878068969523719160307)⟩⟩,⟨⟨(-48836716802886243802220521142),(-48836716802886243800301262422)⟩,⟨(-46993152654139820991757141621),(-46993152654139820991176471158)⟩⟩,⟨⟨(-49902784160230928602498832578),(-49902784160230928600533203189)⟩,⟨(-48018976447035198879767856707),(-48018976447035198879170204831)⟩⟩,⟨⟨(-50968108827519318223063657208),(-50968108827519318221080866302)⟩,⟨(-49044085586090699300577410363),(-49044085586090699299990864339)⟩⟩,⟨⟨(-52019173760407361914113762955),(-52019173760407361912080295479)⟩,⟨(-50055473289321845906160934112),(-50055473289321845905552874366)⟩⟩,⟨⟨(-53068808222202830134706524392),(-53068808222202830132627130212)⟩,⟨(-51065484521102381801834666514),(-51065484521102381801209626522)⟩⟩,⟨⟨(-54104220838967467992301157031),(-54104220838967467990172438808)⟩,⟨(-52061810776121379278163538194),(-52061810776121379277517880150)⟩⟩,⟨⟨(-55137548575880762631362308747),(-55137548575880762629194674063)⟩,⟨(-53056130854568041697546853732),(-53056130854568041696890538285)⟩⟩]
noncomputable def column0_1_r0_3 : Fin 16 → CBox := ![⟨⟨(-56156670384966882376654981138),(-56156670384966882374442420941)⟩,⟨(-54036781272589524416343593922),(-54036781272589524415670470557)⟩⟩,⟨⟨(-57173082889346151025923505354),(-57173082889346151023664965493)⟩,⟨(-55014824660941311801125686987),(-55014824660941311800434671105)⟩⟩,⟨⟨(-58175286878534826679423900689),(-58175286878534826677118939768)⟩,⟨(-55979195899176309597688315858),(-55979195899176309596978614357)⟩⟩,⟨⟨(-59174184295460243032643081828),(-59174184295460243030341635905)⟩,⟨(-56940385386767494549038598812),(-56940385386767494548358176959)⟩⟩,⟨⟨(-60158855062333057633661438364),(-60158855062333057631310608627)⟩,⟨(-57887885273962785791763009442),(-57887885273962785791060596493)⟩⟩,⟨⟨(-61139646774134726473646370158),(-61139646774134726471250809112)⟩,⟨(-58831652538675531387730314863),(-58831652538675531387010287126)⟩⟩,⟨⟨(-62106180694855959235220775132),(-62106180694855959232781454616)⟩,⟨(-59761700237524378291962055058),(-59761700237524378291224978038)⟩⟩,⟨⟨(-63068285859916397837216097893),(-63068285859916397834735466964)⟩,⟨(-60687486364251667551252835021),(-60687486364251667550500950505)⟩⟩,⟨⟨(-64016091286586316731224394903),(-64016091286586316728699962163)⟩,⟨(-61599512561297110511742664154),(-61599512561297110510973204058)⟩⟩,⟨⟨(-64958939340497661771417715742),(-64958939340497661768861972052)⟩,⟨(-62506768524181493585306323643),(-62506768524181493584531178781)⟩⟩,⟨⟨(-65887436819631572712811394911),(-65887436819631572710212975984)⟩,⟨(-63400215640047914274228418944),(-63400215640047914273436281973)⟩⟩,⟨⟨(-66810467944816676739410142660),(-66810467944816676736774380290)⟩,⟨(-64288402754374619219763036442),(-64288402754374619218958896163)⟩⟩,⟨⟨(-67719090451193890521909756262),(-67719090451193890519234890096)⟩,⟨(-65162725168789013936781064745),(-65162725168789013935962853700)⟩⟩,⟨⟨(-68621756019654473383875633062),(-68621756019654473381162499396)⟩,⟨(-66031315517020554069715103316),(-66031315517020554068883471792)⟩⟩,⟨⟨(-69509949201036450703228543189),(-69509949201036450700476520750)⟩,⟨(-66885979804292678583255116402),(-66885979804292678582409091370)⟩⟩,⟨⟨(-70391712193813509571261216155),(-70391712193813509568471315931)⟩,⟨(-67734456639694820210090308617),(-67734456639694820209230696191)⟩⟩]
noncomputable def column0_1_r0_4 : Fin 16 → CBox := ![⟨⟨(-71258934622973220004441036119),(-71258934622973220001689500642)⟩,⟨(-68568941811232553507890114505),(-68568941811232553507089902119)⟩⟩,⟨⟨(-72119270029093191232088571444),(-72119270029093191229287550412)⟩,⟨(-69396799941760439164001663619),(-69396799941760439163176138727)⟩⟩,⟨⟨(-72964993460313304081693344011),(-72964993460313304078846291677)⟩,⟨(-70210597692885282670886311360),(-70210597692885282670038418990)⟩⟩,⟨⟨(-73803388657376576763326359251),(-73803388657376576760436660520)⟩,⟨(-71017343847404899042482744242),(-71017343847404899041615551529)⟩⟩,⟨⟨(-74627098285122606642259781063),(-74627098285122606639328857219)⟩,⟨(-71809958806260327012769457566),(-71809958806260327011883951404)⟩⟩,⟨⟨(-75443053403218161398860781080),(-75443053403218161395886449575)⟩,⟨(-72595111984725529378594121498),(-72595111984725529377688000688)⟩⟩,⟨⟨(-76244248121117075183087653386),(-76244248121117075180077942512)⟩,⟨(-73366061961479269626971708983),(-73366061961479269626052316073)⟩⟩,⟨⟨(-77037276391381794198302620273),(-77037276391381794195252799735)⟩,⟨(-74129153770333134321410456297),(-74129153770333134320473027837)⟩⟩,⟨⟨(-77815469049967882124212914938),(-77815469049967882121122017054)⟩,⟨(-74877970005193248323902188961),(-74877970005193248322945409172)⟩⟩,⟨⟨(-78585097138824961219922227188),(-78585097138824961216813348812)⟩,⟨(-75618544978989134712556598574),(-75618544978989134711602470369)⟩⟩,⟨⟨(-79339814800775635972487733416),(-79339814800775635969337369081)⟩,⟨(-76344772387804779790481006927),(-76344772387804779789506525593)⟩⟩,⟨⟨(-80085583130664096360457272141),(-80085583130664096357270117172)⟩,⟨(-77062388297828446848290061402),(-77062388297828446847299513000)⟩⟩,⟨⟨(-80816367322455405387783327158),(-80816367322455405384557416238)⟩,⟨(-77765585714245505798026974174),(-77765585714245505797018079097)⟩⟩,⟨⟨(-81537830379687563398483073656),(-81537830379687563395227567744)⟩,⟨(-78459813864751100475884530408),(-78459813864751100474865862133)⟩⟩,⟨⟨(-82244237338764998506096491586),(-82244237338764998502802784629)⟩,⟨(-79139554278052403994008191766),(-79139554278052403992971078774)⟩⟩,⟨⟨(-82940963969010156757994619333),(-82940963969010156754668595451)⟩,⟨(-79809979790591775614989963296),(-79809979790591775613939816612)⟩⟩]
noncomputable def column0_1_r0_5 : Fin 16 → CBox := ![⟨⟨(-83622564885704135709083887254),(-83622564885704135705723513243)⟩,⟨(-80465850578480383003330092519),(-80465850578480383002264563541)⟩⟩,⟨⟨(-84294138577486610823527343222),(-84294138577486610820133389617)⟩,⟨(-81112072664699187622550798139),(-81112072664699187621470368352)⟩⟩,⟨⟨(-84950519831010831763220955576),(-84950519831010831759791573980)⟩,⟨(-81743675820387909213468931074),(-81743675820387909212371427979)⟩⟩,⟨⟨(-85596538987522582851765946406),(-85596538987522582848302456714)⟩,⟨(-82365308043577433328582289436),(-82365308043577433327468714456)⟩⟩,⟨⟨(-86227302375482680929414301763),(-86227302375482680925916329422)⟩,⟨(-82972260396633638288678176781),(-82972260396633638287547773981)⟩⟩,⟨⟨(-86847380574940545547894445563),(-86847380574940545544513946367)⟩,⟨(-83568930922259665945790504721),(-83568930922259665944789216608)⟩⟩,⟨⟨(-87452143535854231264692411860),(-87452143535854231261270073541)⟩,⟨(-84150864352725385234423203519),(-84150864352725385233397334731)⟩⟩,⟨⟨(-88045909780575486901515800262),(-88045909780575486898056156037)⟩,⟨(-84722216188101268817802570883),(-84722216188101268816756198410)⟩⟩,⟨⟨(-88624305608966800484512975713),(-88624305608966800481019144123)⟩,⟨(-85278777833467737960384883144),(-85278777833467737959320609312)⟩⟩,⟨⟨(-89191404563291638404211500946),(-89191404563291638400684523854)⟩,⟨(-85824469056695405392185944281),(-85824469056695405391104478741)⟩⟩,⟨⟨(-89743082616973589530106354832),(-89743082616973589526550503988)⟩,⟨(-86355321511360877551632353502),(-86355321511360877550537406944)⟩⟩,⟨⟨(-90283174834126918863586418502),(-90283174834126918860003039877)⟩,⟨(-86875025489628705059146997311),(-86875025489628705058039564524)⟩⟩,⟨⟨(-90807800733330533654376050980),(-90807800733330533650760560019)⟩,⟨(-87379846996510465846560382513),(-87379846996510465845435651029)⟩⟩,⟨⟨(-91320562871286602585775190276),(-91320562871286602582135866880)⟩,⟨(-87873252593809106546798176151),(-87873252593809106545663805728)⟩⟩,⟨⟨(-91817818689331794955892159586),(-91817818689331794952224854042)⟩,⟨(-88351737227816605519619727411),(-88351737227816605518471322972)⟩⟩,⟨⟨(-92302943715722059947064674368),(-92302943715722059943368565801)⟩,⟨(-88818549002111678512356932192),(-88818549002111678511193389348)⟩⟩]
noncomputable def column0_1_r0_6 : Fin 16 → CBox := ![⟨⟨(-92772528160957989227115770474),(-92772528160957989223407525495)⟩,⟨(-89270406845218719925236752568),(-89270406845218719924073705867)⟩⟩,⟨⟨(-93229725547044399277221031926),(-93229725547044399273481914264)⟩,⟨(-89710345235101690097798170885),(-89710345235101690096617270196)⟩⟩,⟨⟨(-93671354135815031221513325066),(-93671354135815031217753915999)⟩,⟨(-90135302542782621582978279564),(-90135302542782621581789303092)⟩⟩,⟨⟨(-94100350039536556448039010088),(-94100350039536556444250156288)⟩,⟨(-90548104043607403861037739204),(-90548104043607403859831551640)⟩⟩,⟨⟨(-94513755259951778682684345347),(-94513755259951778678872141705)⟩,⟨(-90945903402425945744099418931),(-90945903402425945742881480884)⟩⟩,⟨⟨(-94914292698040905299411556159),(-94914292698040905295573698031)⟩,⟨(-91331320731928079604184827779),(-91331320731928079602952587994)⟩⟩,⟨⟨(-95299224164355378711106447001),(-95299224164355378707295188387)⟩,⟨(-91701721208088443914877462899),(-91701721208088443913680798214)⟩⟩,⟨⟨(-95671063173512853653450618885),(-95671063173512853649610294543)⟩,⟨(-92059523461475563711053744716),(-92059523461475563709838751793)⟩⟩,⟨⟨(-96027287770934307127236272133),(-96027287770934307123372577743)⟩,⟨(-92402300740164300762855518641),(-92402300740164300761627273330)⟩⟩,⟨⟨(-96370205558044188550015047379),(-96370205558044188546131453049)⟩,⟨(-92732273534660635462090462589),(-92732273534660635460851959013)⟩⟩,⟨⟨(-96697507577810490789096431396),(-96697507577810490785190435731)⟩,⟨(-93047220050024606813073277046),(-93047220050024606811821703384)⟩⟩,⟨⟨(-97011298659173172573791241330),(-97011298659173172569869388199)⟩,⟨(-93349165658848020294159596942),(-93349165658848020292900899750)⟩⟩,⟨⟨(-97309479923753571667728085180),(-97309479923753571663787941719)⟩,⟨(-93636090714469347692938901950),(-93636090714469347691670335505)⟩⟩,⟨⟨(-97593956253311594762938170702),(-97593956253311594758976826263)⟩,⟨(-93909828190216683237276397667),(-93909828190216683235994805884)⟩⟩,⟨⟨(-97862836231602274215172783283),(-97862836231602274211215830412)⟩,⟨(-94168558069959724092914196798),(-94168558069959724091643801766)⟩⟩,⟨⟨(-98117827318132162268174432267),(-98117827318132162264200049987)⟩,⟨(-94413923357374700799021590985),(-94413923357374700797741035377)⟩⟩]
noncomputable def column0_1_r0_7 : Fin 16 → CBox := ![⟨⟨(-98357243230529944045536423398),(-98357243230529944041548015921)⟩,⟨(-94644301426493266081663695205),(-94644301426493266080375850924)⟩⟩,⟨⟨(-98582596243772795321767800536),(-98582596243772795317762910645)⟩,⟨(-94861147464590688555126779087),(-94861147464590688553828917080)⟩⟩,⟨⟨(-98792403157023610422967910744),(-98792403157023610418960695582)⟩,⟨(-95063034260996026154243155586),(-95063034260996026152948495524)⟩⟩,⟨⟨(-98987983022727566818459607280),(-98987983022727566814439721516)⟩,⟨(-95251231074516442955670527425),(-95251231074516442954368745661)⟩⟩,⟨⟨(-99168053934458365226699122860),(-99168053934458365222675423328)⟩,⟨(-95424504390118105957142384760),(-95424504390118105955841601700)⟩⟩,⟨⟨(-99333743418307214337002106454),(-99333743418307214332966027419)⟩,⟨(-95583939170288144597506339404),(-95583939170288144596197939817)⟩⟩,⟨⟨(-99483969331161427442182522209),(-99483969331161427438141202272)⟩,⟨(-95728494122330873260226350991),(-95728494122330873258916803089)⟩⟩,⟨⟨(-99619669111565349576516121840),(-99619669111565349572469996169)⟩,⟨(-95859071296906169172750024775),(-95859071296906169171439370696)⟩⟩,⟨⟨(-99739959096872957559385893088),(-99739959096872957555335056928)⟩,⟨(-95974820389236441834553560239),(-95974820389236441833241492118)⟩⟩,⟨⟨(-99845587826599698676110944615),(-99845587826599698672054667379)⟩,⟨(-96076461681806262182657261844),(-96076461681806262181342696567)⟩⟩,⟨⟨(-99935869077523485122343951305),(-99935869077523485118286072225)⟩,⟨(-96163334856012302606753373030),(-96163334856012302605439607004)⟩⟩,⟨⟨(-100011363434150925725337744828),(-100011363434150925721277957352)⟩,⟨(-96235979334547553340104943367),(-96235979334547553338791298247)⟩⟩,⟨⟨(-100071581308260701151181549311),(-100071581308260701147123432790)⟩,⟨(-96293924010926396403530230522),(-96293924010926396402219754483)⟩⟩,⟨⟨(-100116896033434818521914884191),(-100116896033434818517859931563)⟩,⟨(-96337528125555614028921458148),(-96337528125555614027615201393)⟩⟩,⟨⟨(-100147014084671332583670559412),(-100147014084671332579621893581)⟩,⟨(-96366509233870394586701310657),(-96366509233870394585401884214)⟩⟩,⟨⟨(-100162122012156846651245317311),(-100162122012156846647206987577)⟩,⟨(-96381046843871492741396360109),(-96381046843871492740107271266)⟩⟩]
noncomputable def column0_1_r0_8 : Fin 16 → CBox := ![⟨⟨(-100162122012156846651245317311),(-100162122012156846647206987577)⟩,⟨(-96381046843871492741396360109),(-96381046843871492740107271266)⟩⟩,⟨⟨(-100147014084671332583670559412),(-100147014084671332579621893581)⟩,⟨(-96366509233870394586701310657),(-96366509233870394585401884214)⟩⟩,⟨⟨(-100116896033434818521914884191),(-100116896033434818517859931563)⟩,⟨(-96337528125555614028921458148),(-96337528125555614027615201393)⟩⟩,⟨⟨(-100071581308260701151181549311),(-100071581308260701147123432790)⟩,⟨(-96293924010926396403530230522),(-96293924010926396402219754483)⟩⟩,⟨⟨(-100011363434150925725337744828),(-100011363434150925721277957352)⟩,⟨(-96235979334547553340104943367),(-96235979334547553338791298247)⟩⟩,⟨⟨(-99935869077523485122343951305),(-99935869077523485118286072225)⟩,⟨(-96163334856012302606753373030),(-96163334856012302605439607004)⟩⟩,⟨⟨(-99845587826599698676110944615),(-99845587826599698672054667379)⟩,⟨(-96076461681806262182657261844),(-96076461681806262181342696567)⟩⟩,⟨⟨(-99739959096872957559385893088),(-99739959096872957555335056928)⟩,⟨(-95974820389236441834553560239),(-95974820389236441833241492118)⟩⟩,⟨⟨(-99619669111565349576516121840),(-99619669111565349572469996169)⟩,⟨(-95859071296906169172750024775),(-95859071296906169171439370696)⟩⟩,⟨⟨(-99483969331161427442182522209),(-99483969331161427438141202272)⟩,⟨(-95728494122330873260226350991),(-95728494122330873258916803089)⟩⟩,⟨⟨(-99333743418307214337002106454),(-99333743418307214332966027419)⟩,⟨(-95583939170288144597506339404),(-95583939170288144596197939817)⟩⟩,⟨⟨(-99168053934458365226699122860),(-99168053934458365222675423328)⟩,⟨(-95424504390118105957142384760),(-95424504390118105955841601700)⟩⟩,⟨⟨(-98987983022727566818459607280),(-98987983022727566814439721516)⟩,⟨(-95251231074516442955670527425),(-95251231074516442954368745661)⟩⟩,⟨⟨(-98792403157023610422967910744),(-98792403157023610418960695582)⟩,⟨(-95063034260996026154243155586),(-95063034260996026152948495524)⟩⟩,⟨⟨(-98582596243772795321767800536),(-98582596243772795317762910645)⟩,⟨(-94861147464590688555126779087),(-94861147464590688553828917080)⟩⟩,⟨⟨(-98357243230529944045536423398),(-98357243230529944041548015921)⟩,⟨(-94644301426493266081663695205),(-94644301426493266080375850924)⟩⟩]
noncomputable def column0_1_r0_9 : Fin 16 → CBox := ![⟨⟨(-98117827318132162268174432267),(-98117827318132162264200049987)⟩,⟨(-94413923357374700799021590985),(-94413923357374700797741035377)⟩⟩,⟨⟨(-97862836231602274215172783283),(-97862836231602274211215830412)⟩,⟨(-94168558069959724092914196798),(-94168558069959724091643801766)⟩⟩,⟨⟨(-97593956253311594762938170702),(-97593956253311594758976826263)⟩,⟨(-93909828190216683237276397667),(-93909828190216683235994805884)⟩⟩,⟨⟨(-97309479923753571667728085180),(-97309479923753571663787941719)⟩,⟨(-93636090714469347692938901950),(-93636090714469347691670335505)⟩⟩,⟨⟨(-97011298659173172573791241330),(-97011298659173172569869388199)⟩,⟨(-93349165658848020294159596942),(-93349165658848020292900899750)⟩⟩,⟨⟨(-96697507577810490789096431396),(-96697507577810490785190435731)⟩,⟨(-93047220050024606813073277046),(-93047220050024606811821703384)⟩⟩,⟨⟨(-96370205558044188550015047379),(-96370205558044188546131453049)⟩,⟨(-92732273534660635462090462589),(-92732273534660635460851959013)⟩⟩,⟨⟨(-96027287770934307127236272133),(-96027287770934307123372577743)⟩,⟨(-92402300740164300762855518641),(-92402300740164300761627273330)⟩⟩,⟨⟨(-95671063173512853653450618885),(-95671063173512853649610294543)⟩,⟨(-92059523461475563711053744716),(-92059523461475563709838751793)⟩⟩,⟨⟨(-95299224164355378711106447001),(-95299224164355378707295188387)⟩,⟨(-91701721208088443914877462899),(-91701721208088443913680798214)⟩⟩,⟨⟨(-94914292698040905299411556159),(-94914292698040905295573698031)⟩,⟨(-91331320731928079604184827779),(-91331320731928079602952587994)⟩⟩,⟨⟨(-94513755259951778682684345347),(-94513755259951778678872141705)⟩,⟨(-90945903402425945744099418931),(-90945903402425945742881480884)⟩⟩,⟨⟨(-94100350039536556448039010088),(-94100350039536556444250156288)⟩,⟨(-90548104043607403861037739204),(-90548104043607403859831551640)⟩⟩,⟨⟨(-93671354135815031221513325066),(-93671354135815031217753915999)⟩,⟨(-90135302542782621582978279564),(-90135302542782621581789303092)⟩⟩,⟨⟨(-93229725547044399277221031926),(-93229725547044399273481914264)⟩,⟨(-89710345235101690097798170885),(-89710345235101690096617270196)⟩⟩,⟨⟨(-92772528160957989227115770474),(-92772528160957989223407525495)⟩,⟨(-89270406845218719925236752568),(-89270406845218719924073705867)⟩⟩]
noncomputable def column0_1_r0_10 : Fin 16 → CBox := ![⟨⟨(-92302943715722059947064674368),(-92302943715722059943368565801)⟩,⟨(-88818549002111678512356932192),(-88818549002111678511193389348)⟩⟩,⟨⟨(-91817818689331794955892159586),(-91817818689331794952224854042)⟩,⟨(-88351737227816605519619727411),(-88351737227816605518471322972)⟩⟩,⟨⟨(-91320562871286602585775190276),(-91320562871286602582135866880)⟩,⟨(-87873252593809106546798176151),(-87873252593809106545663805728)⟩⟩,⟨⟨(-90807800733330533654376050980),(-90807800733330533650760560019)⟩,⟨(-87379846996510465846560382513),(-87379846996510465845435651029)⟩⟩,⟨⟨(-90283174834126918863586418502),(-90283174834126918860003039877)⟩,⟨(-86875025489628705059146997311),(-86875025489628705058039564524)⟩⟩,⟨⟨(-89743082616973589530106354832),(-89743082616973589526550503988)⟩,⟨(-86355321511360877551632353502),(-86355321511360877550537406944)⟩⟩,⟨⟨(-89191404563291638404211500946),(-89191404563291638400684523854)⟩,⟨(-85824469056695405392185944281),(-85824469056695405391104478741)⟩⟩,⟨⟨(-88624305608966800484512975713),(-88624305608966800481019144123)⟩,⟨(-85278777833467737960384883144),(-85278777833467737959320609312)⟩⟩,⟨⟨(-88045909780575486901515800262),(-88045909780575486898056156037)⟩,⟨(-84722216188101268817802570883),(-84722216188101268816756198410)⟩⟩,⟨⟨(-87452143535854231264692411860),(-87452143535854231261270073541)⟩,⟨(-84150864352725385234423203519),(-84150864352725385233397334731)⟩⟩,⟨⟨(-86847380574940545547894445563),(-86847380574940545544513946367)⟩,⟨(-83568930922259665945790504721),(-83568930922259665944789216608)⟩⟩,⟨⟨(-86227302375482680929414301763),(-86227302375482680925916329422)⟩,⟨(-82972260396633638288678176781),(-82972260396633638287547773981)⟩⟩,⟨⟨(-85596538987522582851765946406),(-85596538987522582848302456714)⟩,⟨(-82365308043577433328582289436),(-82365308043577433327468714456)⟩⟩,⟨⟨(-84950519831010831763220955576),(-84950519831010831759791573980)⟩,⟨(-81743675820387909213468931074),(-81743675820387909212371427979)⟩⟩,⟨⟨(-84294138577486610823527343222),(-84294138577486610820133389617)⟩,⟨(-81112072664699187622550798139),(-81112072664699187621470368352)⟩⟩,⟨⟨(-83622564885704135709083887254),(-83622564885704135705723513243)⟩,⟨(-80465850578480383003330092519),(-80465850578480383002264563541)⟩⟩]
noncomputable def column0_1_r0_11 : Fin 16 → CBox := ![⟨⟨(-82940963969010156757994619333),(-82940963969010156754668595451)⟩,⟨(-79809979790591775614989963296),(-79809979790591775613939816612)⟩⟩,⟨⟨(-82244237338764998506096491586),(-82244237338764998502802784629)⟩,⟨(-79139554278052403994008191766),(-79139554278052403992971078774)⟩⟩,⟨⟨(-81537830379687563398483073656),(-81537830379687563395227567744)⟩,⟨(-78459813864751100475884530408),(-78459813864751100474865862133)⟩⟩,⟨⟨(-80816367322455405387783327158),(-80816367322455405384557416238)⟩,⟨(-77765585714245505798026974174),(-77765585714245505797018079097)⟩⟩,⟨⟨(-80085583130664096360457272141),(-80085583130664096357270117172)⟩,⟨(-77062388297828446848290061402),(-77062388297828446847299513000)⟩⟩,⟨⟨(-79339814800775635972487733416),(-79339814800775635969337369081)⟩,⟨(-76344772387804779790481006927),(-76344772387804779789506525593)⟩⟩,⟨⟨(-78585097138824961219922227188),(-78585097138824961216813348812)⟩,⟨(-75618544978989134712556598574),(-75618544978989134711602470369)⟩⟩,⟨⟨(-77815469049967882124212914938),(-77815469049967882121122017054)⟩,⟨(-74877970005193248323902188961),(-74877970005193248322945409172)⟩⟩,⟨⟨(-77037276391381794198302620273),(-77037276391381794195252799735)⟩,⟨(-74129153770333134321410456297),(-74129153770333134320473027837)⟩⟩,⟨⟨(-76244248121117075183087653386),(-76244248121117075180077942512)⟩,⟨(-73366061961479269626971708983),(-73366061961479269626052316073)⟩⟩,⟨⟨(-75443053403218161398860781080),(-75443053403218161395886449575)⟩,⟨(-72595111984725529378594121498),(-72595111984725529377688000688)⟩⟩,⟨⟨(-74627098285122606642259781063),(-74627098285122606639328857219)⟩,⟨(-71809958806260327012769457566),(-71809958806260327011883951404)⟩⟩,⟨⟨(-73803388657376576763326359251),(-73803388657376576760436660520)⟩,⟨(-71017343847404899042482744242),(-71017343847404899041615551529)⟩⟩,⟨⟨(-72964993460313304081693344011),(-72964993460313304078846291677)⟩,⟨(-70210597692885282670886311360),(-70210597692885282670038418990)⟩⟩,⟨⟨(-72119270029093191232088571444),(-72119270029093191229287550412)⟩,⟨(-69396799941760439164001663619),(-69396799941760439163176138727)⟩⟩,⟨⟨(-71258934622973220004441036119),(-71258934622973220001689500642)⟩,⟨(-68568941811232553507890114505),(-68568941811232553507089902119)⟩⟩]
noncomputable def column0_1_r0_12 : Fin 16 → CBox := ![⟨⟨(-70391712193813509571261216155),(-70391712193813509568471315931)⟩,⟨(-67734456639694820210090308617),(-67734456639694820209230696191)⟩⟩,⟨⟨(-69509949201036450703228543189),(-69509949201036450700476520750)⟩,⟨(-66885979804292678583255116402),(-66885979804292678582409091370)⟩⟩,⟨⟨(-68621756019654473383875633062),(-68621756019654473381162499396)⟩,⟨(-66031315517020554069715103316),(-66031315517020554068883471792)⟩⟩,⟨⟨(-67719090451193890521909756262),(-67719090451193890519234890096)⟩,⟨(-65162725168789013936781064745),(-65162725168789013935962853700)⟩⟩,⟨⟨(-66810467944816676739410142660),(-66810467944816676736774380290)⟩,⟨(-64288402754374619219763036442),(-64288402754374619218958896163)⟩⟩,⟨⟨(-65887436819631572712811394911),(-65887436819631572710212975984)⟩,⟨(-63400215640047914274228418944),(-63400215640047914273436281973)⟩⟩,⟨⟨(-64958939340497661771417715742),(-64958939340497661768861972052)⟩,⟨(-62506768524181493585306323643),(-62506768524181493584531178781)⟩⟩,⟨⟨(-64016091286586316731224394903),(-64016091286586316728699962163)⟩,⟨(-61599512561297110511742664154),(-61599512561297110510973204058)⟩⟩,⟨⟨(-63068285859916397837216097893),(-63068285859916397834735466964)⟩,⟨(-60687486364251667551252835021),(-60687486364251667550500950505)⟩⟩,⟨⟨(-62106180694855959235220775132),(-62106180694855959232781454616)⟩,⟨(-59761700237524378291962055058),(-59761700237524378291224978038)⟩⟩,⟨⟨(-61139646774134726473646370158),(-61139646774134726471250809112)⟩,⟨(-58831652538675531387730314863),(-58831652538675531387010287126)⟩⟩,⟨⟨(-60158855062333057633661438364),(-60158855062333057631310608627)⟩,⟨(-57887885273962785791763009442),(-57887885273962785791060596493)⟩⟩,⟨⟨(-59174184295460243032643081828),(-59174184295460243030341635905)⟩,⟨(-56940385386767494549038598812),(-56940385386767494548358176959)⟩⟩,⟨⟨(-58175286878534826679423900689),(-58175286878534826677118939768)⟩,⟨(-55979195899176309597688315858),(-55979195899176309596978614357)⟩⟩,⟨⟨(-57173082889346151025923505354),(-57173082889346151023664965493)⟩,⟨(-55014824660941311801125686987),(-55014824660941311800434671105)⟩⟩,⟨⟨(-56156670384966882376654981138),(-56156670384966882374442420941)⟩,⟨(-54036781272589524416343593922),(-54036781272589524415670470557)⟩⟩]
noncomputable def column0_1_r0_13 : Fin 16 → CBox := ![⟨⟨(-55137548575880762631362308747),(-55137548575880762629194674063)⟩,⟨(-53056130854568041697546853732),(-53056130854568041696890538285)⟩⟩,⟨⟨(-54104220838967467992301157031),(-54104220838967467990172438808)⟩,⟨(-52061810776121379278163538194),(-52061810776121379277517880150)⟩⟩,⟨⟨(-53068808222202830134706524392),(-53068808222202830132627130212)⟩,⟨(-51065484521102381801834666514),(-51065484521102381801209626522)⟩⟩,⟨⟨(-52019173760407361914113762955),(-52019173760407361912080295479)⟩,⟨(-50055473289321845906160934112),(-50055473289321845905552874366)⟩⟩,⟨⟨(-50968108827519318223063657208),(-50968108827519318221080866302)⟩,⟨(-49044085586090699300577410363),(-49044085586090699299990864339)⟩⟩,⟨⟨(-49902784160230928602498832578),(-49902784160230928600533203189)⟩,⟨(-48018976447035198879767856707),(-48018976447035198879170204831)⟩⟩,⟨⟨(-48836716802886243802220521142),(-48836716802886243800301262422)⟩,⟨(-46993152654139820991757141621),(-46993152654139820991176471158)⟩⟩,⟨⟨(-47756325749257686644692101436),(-47756325749257686642819894368)⟩,⟨(-45953545878068969524282565434),(-45953545878068969523719160307)⟩⟩,⟨⟨(-46675917248613400674147712577),(-46675917248613400672321795103)⟩,⟨(-44913922313599405413758795382),(-44913922313599405413211921845)⟩⟩,⟨⟨(-45581090124830186185157187920),(-45581090124830186183374572440)⟩,⟨(-43860424422545501058347671712),(-43860424422545501057814081133)⟩⟩,⟨⟨(-44487013233185145102336874035),(-44487013233185145100601004227)⟩,⟨(-42807648442703145243876167110),(-42807648442703145243359192619)⟩⟩,⟨⟨(-43378385931647065403971604445),(-43378385931647065402261204427)⟩,⟨(-41740871324413180698551277289),(-41740871324413180698030068925)⟩⟩,⟨⟨(-42271325079137887374608309479),(-42271325079137887372948862495)⟩,⟨(-40675601522404063164005546779),(-40675601522404063163504666417)⟩⟩,⟨⟨(-41149537991221482707985011583),(-41149537991221482706374331971)⟩,⟨(-39596161393767425467437586120),(-39596161393767425466954548815)⟩⟩,⟨⟨(-40030189663707965554003518417),(-40030189663707965552439924268)⟩,⟨(-38519067963422614613546822131),(-38519067963422614613080072692)⟩⟩,⟨⟨(-38895886391455750092010672385),(-38895886391455750090497250542)⟩,⟨(-37427584130793464683540494601),(-37427584130793464683092615623)⟩⟩]
noncomputable def column0_1_r0_14 : Fin 16 → CBox := ![⟨⟨(-37764959745782167173247791561),(-37764959745782167171767492929)⟩,⟨(-36339349458604525326671467925),(-36339349458604525326226141451)⟩⟩,⟨⟨(-36618785523137895750346176208),(-36618785523137895748914504857)⟩,⟨(-35236442798634725059103185713),(-35236442798634725058674935234)⟩⟩,⟨⟨(-35477003336654443686195981296),(-35477003336654443684810546426)⟩,⟨(-34137762377431157503618652492),(-34137762377431157503205291328)⟩⟩,⟨⟨(-34319603042534723127695399920),(-34319603042534723126362435725)⟩,⟨(-33024053425147536339850786898),(-33024053425147536339457908990)⟩⟩,⟨⟨(-33167703141944086271752816216),(-33167703141944086270455989412)⟩,⟨(-31915637229005024094955224892),(-31915637229005024094567256132)⟩⟩,⟨⟨(-31999718726471072330800252651),(-31999718726471072329552632317)⟩,⟨(-30791743701200636930357765413),(-30791743701200636929986864525)⟩⟩,⟨⟨(-30838456118783685884717469114),(-30838456118783685883509633873)⟩,⟨(-29674318235953704693155370567),(-29674318235953704692792646094)⟩⟩,⟨⟨(-29660523164173378280824280942),(-29660523164173378279667032268)⟩,⟨(-28540851721901050822607348422),(-28540851721901050822262761892)⟩⟩,⟨⟨(-28490673221862566553249567413),(-28490673221862566552141355467)⟩,⟨(-27415163090060025285632028068),(-27415163090060025285304297709)⟩⟩,⟨⟨(-27303416190504248021624539702),(-27303416190504248020558816942)⟩,⟨(-26272724478973356682546472239),(-26272724478973356682228846381)⟩⟩,⟨⟨(-26125779465830798798399375439),(-26125779465830798797384282444)⟩,⟨(-25139543012310348165201504618),(-25139543012310348164902065951)⟩⟩,⟨⟨(-24929804891098692667014519638),(-24929804891098692666043479656)⟩,⟨(-23988715941201132046954245460),(-23988715941201132046666190077)⟩⟩,⟨⟨(-23745214534701743939296977839),(-23745214534701743938369534520)⟩,⟨(-22848843339292443595823170274),(-22848843339292443595546354198)⟩⟩,⟨⟨(-22541100864556438565584475368),(-22541100864556438564708163749)⟩,⟨(-21690184419970276426078355164),(-21690184419970276425819522827)⟩⟩,⟨⟨(-21350434376680880407104511624),(-21350434376680880406273488171)⟩,⟨(-20544465057820243452158183025),(-20544465057820243451912060114)⟩⟩,⟨⟨(-20138716125252464465636544887),(-20138716125252464464852067671)⟩,⟨(-19378488626746612489096907573),(-19378488626746612488864158882)⟩⟩]
noncomputable def column0_1_r0_15 : Fin 16 → CBox := ![⟨⟨(-18942914667987845094823913273),(-18942914667987845094086518914)⟩,⟨(-18227828137998154550020369747),(-18227828137998154549801924296)⟩⟩,⟨⟨(-17724056361181499483814182569),(-17724056361181499483125296384)⟩,⟨(-17054981185433729370571370137),(-17054981185433729370368001668)⟩⟩,⟨⟨(-16524158055702303954067411539),(-16524158055702303953426708000)⟩,⟨(-15900378502652747126400926080),(-15900378502652747126212812910)⟩⟩,⟨⟨(-15298508650941552845630333349),(-15298508650941552845036189363)⟩,⟨(-14720996813034873395591659908),(-14720996813034873395416572593)⟩⟩,⟨⟨(-14095709680065119182972449216),(-14095709680065119182424942221)⟩,⟨(-13563602963674017036776548538),(-13563602963674017036615154012)⟩⟩,⟨⟨(-12863416457788331101576610517),(-12863416457788331101077447083)⟩,⟨(-12377828257670592144088338098),(-12377828257670592143941513841)⟩⟩,⟨⟨(-11659192799329569796510885923),(-11659192799329569796059833298)⟩,⟨(-11219063502044455816169433770),(-11219063502044455816037683548)⟩⟩,⟨⟨(-10420021741238073901778753196),(-10420021741238073901374903331)⟩,⟨(-10026670595442591581713583048),(-10026670595442591581595127046)⟩⟩,⟨⟨(-9216400337971305960888228836),(-9216400337971305960531809935)⟩,⟨(-8868485360145152284717966999),(-8868485360145152284613946464)⟩⟩,⟨⟨(-7969307376213303340133165057),(-7969307376213303339825525225)⟩,⟨(-7668469598186034814264267358),(-7668469598186034814174852464)⟩⟩,⟨⟨(-6769574453262926753952261586),(-6769574453262926753691892283)⟩,⟨(-6514026054817607366941342927),(-6514026054817607366866309934)⟩⟩,⟨⟨(-5511459324147942579986754002),(-5511459324147942579775383806)⟩,⟨(-5303404207374145887011630210),(-5303404207374145886951128831)⟩⟩,⟨⟨(-4322526319102367440630104977),(-4322526319102367440465544606)⟩,⟨(-4159352889854990063696727991),(-4159352889854990063650445197)⟩⟩,⟨⟨(-3043243487890630820824762057),(-3043243487890630820709671808)⟩,⟨(-2928362411572052199892260607),(-2928362411572052199860413868)⟩⟩,⟨⟨(-1887793341088553155446880160),(-1887793341088553155378063613)⟩,⟨(-1816529989419765287734937456),(-1816529989419765287717661492)⟩⟩,⟨⟨(-536329754622069946055195813),(-536329754622069946037194987)⟩,⟨(-516083547009096694060614982),(-516083547009096694057198524)⟩⟩]
noncomputable def column0_1_r0 : Fin 16 → Fin 16 → CBox := ![column0_1_r0_0,column0_1_r0_1,column0_1_r0_2,column0_1_r0_3,column0_1_r0_4,column0_1_r0_5,column0_1_r0_6,column0_1_r0_7,column0_1_r0_8,column0_1_r0_9,column0_1_r0_10,column0_1_r0_11,column0_1_r0_12,column0_1_r0_13,column0_1_r0_14,column0_1_r0_15]
noncomputable def column0_1_r1_0 : Fin 16 → CBox := ![⟨⟨(-178776584874023315354484384),(-178776584874023315342979216)⟩,⟨(-309650128205458016436368989),(-309650128205458016434319114)⟩⟩,⟨⟨(-629264447029517718491981547),(-629264447029517718449666377)⟩,⟨(-1089917993651859172640962474),(-1089917993651859172630596895)⟩⟩,⟨⟨(-1014414495963543606957205285),(-1014414495963543606887606003)⟩,⟨(-1757017446943231319935356364),(-1757017446943231319916248321)⟩⟩,⟨⟨(-1440842106367455813565551541),(-1440842106367455813466331653)⟩,⟨(-2495611733912994038218036795),(-2495611733912994038190267118)⟩⟩,⟨⟨(-1837153108049314193357202823),(-1837153108049314193230176446)⟩,⟨(-3182042524424487532206978126),(-3182042524424487532170677298)⟩⟩,⟨⟨(-2256524817754308918018828668),(-2256524817754308917862555955)⟩,⟨(-3908415632890564420164805757),(-3908415632890564420119785960)⟩⟩,⟨⟨(-2656435792071101113418620190),(-2656435792071101113234276570)⟩,⟨(-4601081758911620888558560415),(-4601081758911620888504911478)⟩⟩,⟨⟨(-3072133445990435320343374868),(-3072133445990435320129971389)⟩,⟨(-5321091216087091370830780200),(-5321091216087091370768367878)⟩⟩,⟨⟨(-3473340580412691300646393309),(-3473340580412691300404825533)⟩,⟨(-6016002357265554949028149829),(-6016002357265554948957076227)⟩⟩,⟨⟨(-3886397599776523265563463647),(-3886397599776523265293442760)⟩,⟨(-6731438101226673489701660262),(-6731438101226673489622610128)⟩⟩,⟨⟨(-4287805485929443700591551923),(-4287805485929443700293133943)⟩,⟨(-7426696954602355286453002859),(-7426696954602355286364908304)⟩⟩,⟨⟨(-4698569893355039727729822288),(-4698569893355039727402641524)⟩,⟨(-8138161778204410222065929123),(-8138161778204410221969092407)⟩⟩,⟨⟨(-5099502883647184281955289766),(-5099502883647184281600217804)⟩,⟨(-8832598087820924037354995945),(-8832598087820924037249943555)⟩⟩,⟨⟨(-5508052685234101318107272532),(-5508052685234101317724100648)⟩,⟨(-9540227101591648275840555648),(-9540227101591648275727687746)⟩⟩,⟨⟨(-5908018787060499828029020756),(-5908018787060499827617472228)⟩,⟨(-10232988711260237622342822082),(-10232988711260237622220801001)⟩⟩,⟨⟨(-6314304889329281698371852841),(-6314304889329281697931624554)⟩,⟨(-10936696882798892730012221848),(-10936696882798892729881154577)⟩⟩]
noncomputable def column0_1_r1_1 : Fin 16 → CBox := ![⟨⟨(-6712905375084154821982200235),(-6712905375084154821514003951)⟩,⟨(-11627093176047967493458144544),(-11627093176047967493318495329)⟩⟩,⟨⟨(-7116811458893626802477741022),(-7116811458893626801981592243)⟩,⟨(-12326679034692146071294909815),(-12326679034692146071147236068)⟩⟩,⟨⟨(-7513700288185479521977172773),(-7513700288185479521453706932)⟩,⟨(-13014110651982165855647013099),(-13014110651982165855491713696)⟩⟩,⟨⟨(-7915071511567247979887519778),(-7915071511567247979334651009)⟩,⟨(-13709306003575466157493902165),(-13709306003575466157327812518)⟩⟩,⟨⟨(-8309934963699564222466113031),(-8309934963699564221886553400)⟩,⟨(-14393229564720679228172547276),(-14393229564720679227999714046)⟩⟩,⟨⟨(-8708593155276932932933869376),(-8708593155276932932327349918)⟩,⟨(-15083725807386208899120902771),(-15083725807386208898941239571)⟩⟩,⟨⟨(-9101138730168082674014967765),(-9101138730168082673379484450)⟩,⟨(-15763634687384014009527883344),(-15763634687384014009337307828)⟩⟩,⟨⟨(-9496891073954188851229403341),(-9496891073954188850567570952)⟩,⟨(-16449097854036015171379216841),(-16449097854036015171182578625)⟩⟩,⟨⟨(-9886841054724459427093644857),(-9886841054724459426403459546)⟩,⟨(-17124511033140630493564409054),(-17124511033140630493357657135)⟩⟩,⟨⟨(-10279485372927895295064086069),(-10279485372927895294344948260)⟩,⟨(-17804590941572222815893222340),(-17804590941572222815675587656)⟩⟩,⟨⟨(-10666572908823690777097640184),(-10666572908823690776353321472)⟩,⟨(-18475046220720382158214659248),(-18475046220720382157992118715)⟩⟩,⟨⟨(-11055901047314695424087822138),(-11055901047314695423315113072)⟩,⟨(-19149382337403014456973134935),(-19149382337403014456740353679)⟩⟩,⟨⟨(-11439867680844907709407928259),(-11439867680844907708611350290)⟩,⟨(-19814432055088521803910472139),(-19814432055088521803674745394)⟩⟩,⟨⟨(-11825667778884814562247395165),(-11825667778884814561421447409)⟩,⟨(-20482657426458694502171191496),(-20482657426458694501923174796)⟩⟩,⟨⟨(-12206261841045965250303319765),(-12206261841045965249450240590)⟩,⟨(-21141865679180835035461911428),(-21141865679180835035204961140)⟩⟩,⟨⟨(-12588319915260722391276407051),(-12588319915260722390395354446)⟩,⟨(-21803609675162715196002880755),(-21803609675162715195735684870)⟩⟩]
noncomputable def column0_1_r1_2 : Fin 16 → CBox := ![⟨⟨(-12965295463818583364203171244),(-12965295463818583363299469731)⟩,⟨(-22456550478476078810124296761),(-22456550478476078809855569374)⟩⟩,⟨⟨(-13343396554569321851539941168),(-13343396554569321850607873060)⟩,⟨(-23111440778053568768128093279),(-23111440778053568767848043615)⟩⟩,⟨⟨(-13716512663740494236206183389),(-13716512663740494235246931129)⟩,⟨(-23757696836260455280462551672),(-23757696836260455280172729289)⟩⟩,⟨⟨(-14090441693045962458419706368),(-14090441693045962457432684290)⟩,⟨(-24405360913442437898403328068),(-24405360913442437898102799850)⟩⟩,⟨⟨(-14459461977215688468213152796),(-14459461977215688467197783495)⟩,⟨(-25044522794647908419130766374),(-25044522794647908418818041355)⟩⟩,⟨⟨(-14829004411061715034340598804),(-14829004411061715033305360617)⟩,⟨(-25684589065621887146325700266),(-25684589065621887146015515571)⟩⟩,⟨⟨(-15193696708276728728619651571),(-15193696708276728727557601883)⟩,⟨(-26316254653527300635008603027),(-26316254653527300634688448679)⟩⟩,⟨⟨(-15558639082871133558288778445),(-15558639082871133557201057448)⟩,⟨(-26948353388159643248255277229),(-26948353388159643247927153107)⟩⟩,⟨⟨(-15918775249752562215142452724),(-15918775249752562214028212544)⟩,⟨(-27572127526841381714569539261),(-27572127526841381714231496184)⟩⟩,⟨⟨(-16278905600962081267657470528),(-16278905600962081266516457326)⟩,⟨(-28195891592483892595054284973),(-28195891592483892594705882695)⟩⟩,⟨⟨(-16634261386743642867755712067),(-16634261386743642866588299855)⟩,⟨(-28811385868221119327860714024),(-28811385868221119327502122898)⟩⟩,⟨⟨(-16989369609173106074616120860),(-16989369609173106073432053644)⟩,⟨(-29426451351654419580346446218),(-29426451351654419579994518603)⟩⟩,⟨⟨(-17339724586802453971638216843),(-17339724586802453970426469302)⟩,⟨(-30033283973593107543696560467),(-30033283973593107543331724619)⟩⟩,⟨⟨(-17689602740734276711841190715),(-17689602740734276710603360819)⟩,⟨(-30639290712661429081100799909),(-30639290712661429080725775913)⟩⟩,⟨⟨(-18034740279655822664378048668),(-18034740279655822663113149945)⟩,⟨(-31237086465672827566898122916),(-31237086465672827566510728090)⟩⟩,⟨⟨(-18379182858626920877403735614),(-18379182858626920876115258656)⟩,⟨(-31833678512740825018528112239),(-31833678512740825018134322971)⟩⟩]
noncomputable def column0_1_r1_3 : Fin 16 → CBox := ![⟨⟨(-18718890128322294125839856546),(-18718890128322294124525944147)⟩,⟨(-32422068763553714649806156353),(-32422068763553714649402282334)⟩⟩,⟨⟨(-19057694296448717008934580850),(-19057694296448717007594909433)⟩,⟨(-33008894796564787080675412193),(-33008894796564787080260802663)⟩⟩,⟨⟨(-19391762292844942226773189275),(-19391762292844942225407757544)⟩,⟨(-33587517539505785758612989515),(-33587517539505785758187168614)⟩⟩,⟨⟨(-19724728098486747677851375998),(-19724728098486747676476863246)⟩,⟨(-34164231232060496729423159288),(-34164231232060496729014906175)⟩⟩,⟨⟨(-20052951687444352544862548176),(-20052951687444352543461467487)⟩,⟨(-34732731164377671475057805666),(-34732731164377671474636357896)⟩⟩,⟨⟨(-20379882258044908824862558866),(-20379882258044908823436500890)⟩,⟨(-35298991523205318832638188918),(-35298991523205318832206172275)⟩⟩,⟨⟨(-20702060231618653078725654112),(-20702060231618653077275089137)⟩,⟨(-35857020142514626975177233035),(-35857020142514626974734986823)⟩⟩,⟨⟨(-21022761953305465946062365892),(-21022761953305465944588155727)⟩,⟨(-36412491818551000530751701013),(-36412491818551000530300570303)⟩⟩,⟨⟨(-21338697095528772244069995702),(-21338697095528772242571456654)⟩,⟨(-36959707536778266307045598493),(-36959707536778266306583922435)⟩⟩,⟨⟨(-21652979780165887257472608013),(-21652979780165887255953954585)⟩,⟨(-37504061114508896151183794186),(-37504061114508896150718707268)⟩⟩,⟨⟨(-21962478939877190904608599454),(-21962478939877190903066190844)⟩,⟨(-38040129384028748564537051367),(-38040129384028748564061769183)⟩⟩,⟨⟨(-22270155981605558913479585702),(-22270155981605558911915255282)⟩,⟨(-38573041652624771531857821866),(-38573041652624771531375337697)⟩⟩,⟨⟨(-22573030150397963507650786622),(-22573030150397963506064095498)⟩,⟨(-39097635101273408362068638847),(-39097635101273408361577712220)⟩⟩,⟨⟨(-22873918673218157794977378037),(-22873918673218157793368666115)⟩,⟨(-39618789310212332441829061990),(-39618789310212332441330083075)⟩⟩,⟨⟨(-23169983067012150234766239622),(-23169983067012150233135448357)⟩,⟨(-40131587882575607149953069841),(-40131587882575607149445454822)⟩⟩,⟨⟨(-23463904064604503190781655821),(-23463904064604503189129188208)⟩,⟨(-40640673983816892126054185171),(-40640673983816892125538417715)⟩⟩]
noncomputable def column0_1_r1_4 : Fin 16 → CBox := ![⟨⟨(-23752978207657740001846046396),(-23752978207657740000197465857)⟩,⟨(-41141365086739532104734068703),(-41141365086739532104253941271)⟩⟩,⟨⟨(-24039756676364397077732973415),(-24039756676364397076059067204)⟩,⟨(-41638079965056263498400998171),(-41638079965056263497905683236)⟩⟩,⟨⟨(-24321664486771101360938904525),(-24321664486771101359240974038)⟩,⟨(-42126358615731169602531786816),(-42126358615731169602023051394)⟩⟩,⟨⟨(-24601129552458858921487545584),(-24601129552458858919766794339)⟩,⟨(-42610406308442939425489646545),(-42610406308442939424969330917)⟩⟩,⟨⟨(-24875699428374202214469580135),(-24875699428374202212726632626)⟩,⟨(-43085975283756196207661674540),(-43085975283756196207130370842)⟩⟩,⟨⟨(-25147684467739387133340767624),(-25147684467739387131574975927)⟩,⟨(-43557067190835317627156472899),(-43557067190835317626612800413)⟩⟩,⟨⟨(-25414749373705691728087170126),(-25414749373705691726301361840)⟩,⟨(-44019637176887561776183025390),(-44019637176887561775631389644)⟩⟩,⟨⟨(-25679092130460598066496228911),(-25679092130460598064688911091)⟩,⟨(-44477492262199880592846273778),(-44477492262199880592283816702)⟩⟩,⟨⟨(-25938489683322627375136987486),(-25938489683322627373307989844)⟩,⟨(-44926782003115948994341313377),(-44926782003115948993767245503)⟩⟩,⟨⟨(-26195032379608320407044041303),(-26195032379608320405201150697)⟩,⟨(-45371126987393480827533959144),(-45371126987393480826961482221)⟩⟩,⟨⟨(-26446604933591878657903083258),(-26446604933591878656038617574)⟩,⟨(-45806863432682867874288604156),(-45806863432682867873703915356)⟩⟩,⟨⟨(-26695194376888032120563423452),(-26695194376888032118679039653)⟩,⟨(-46237432978697068108974036841),(-46237432978697068108379707800)⟩⟩,⟨⟨(-26938789107485135129675858844),(-26938789107485135127771055622)⟩,⟨(-46659351428547303478816184505),(-46659351428547303478210847458)⟩⟩,⟨⟨(-27179276793229187799912810226),(-27179276793229187797990736907)⟩,⟨(-47075888318850660285530718245),(-47075888318850660284919517280)⟩⟩,⟨⟨(-27414745779588332835787574819),(-27414745779588332833845517253)⟩,⟨(-47483732566831442396404915060),(-47483732566831442395782647264)⟩⟩,⟨⟨(-27646987989670052253090526337),(-27646987989670052251130545258)⟩,⟨(-47885987874355065368993977978),(-47885987874355065368363889967)⟩⟩]
noncomputable def column0_1_r1_5 : Fin 16 → CBox := ![⟨⟨(-27874188295234711903457113622),(-27874188295234711901478686544)⟩,⟨(-48279510347088229801998055511),(-48279510347088229801358738124)⟩⟩,⟨⟨(-28098046192495536941608378795),(-28098046192495536939611865484)⟩,⟨(-48667243598819512573530478884),(-48667243598819512572882221011)⟩⟩,⟨⟨(-28316839943670277254842951463),(-28316839943670277252827891722)⟩,⟨(-49046205492232745528081358645),(-49046205492232745527422856787)⟩⟩,⟨⟨(-28532179662507527617694597112),(-28532179662507527615661537261)⟩,⟨(-49419184826146459997149373662),(-49419184826146459996481228673)⟩⟩,⟨⟨(-28742434125160893643580619310),(-28742434125160893641529591085)⟩,⟨(-49783356237980182973206906069),(-49783356237980182972528664388)⟩⟩,⟨⟨(-28949126858313515183077182820),(-28949126858313515181058947824)⟩,⟨(-50141358553355799567474302833),(-50141358553355799566873529965)⟩⟩,⟨⟨(-29150714511951410422012941897),(-29150714511951410419974553237)⟩,⟨(-50490518611635231140653922111),(-50490518611635231140038400838)⟩⟩,⟨⟨(-29348636593525162300957118574),(-29348636593525162298900200192)⟩,⟨(-50833329712860761290681542530),(-50833329712860761290053719046)⟩⟩,⟨⟨(-29541435202988933495292478720),(-29541435202988933493218227892)⟩,⟨(-51167266700080642776230929886),(-51167266700080642775592365587)⟩⟩,⟨⟨(-29730468187763879468528230817),(-29730468187763879466437110783)⟩,⟨(-51494681434017243235311566569),(-51494681434017243234662687244)⟩⟩,⟨⟨(-29914360872324529843829346659),(-29914360872324529841722939614)⟩,⟨(-51813192906816526530979412101),(-51813192906816526530322444166)⟩⟩,⟨⟨(-30094391611375639621658806304),(-30094391611375639619537679823)⟩,⟨(-52125015293777223035488198387),(-52125015293777223034823738714)⟩⟩,⟨⟨(-30269266911110177885258042844),(-30269266911110177883120827489)⟩,⟨(-52427908197906279507936229508),(-52427908197906279507261390617)⟩⟩,⟨⟨(-30440187623762200862393720773),(-30440187623762200860243298279)⟩,⟨(-52723951556285463928078905691),(-52723951556285463927398283437)⟩⟩,⟨⟨(-30605939563110598319101929127),(-30605939563110598316937075415)⟩,⟨(-53011042336689963311771836447),(-53011042336689963311082793783)⟩⟩,⟨⟨(-30767647905240686649495257051),(-30767647905240686647315823005)⟩,⟨(-53291129401267007107414159316),(-53291129401267007106716033608)⟩⟩]
noncomputable def column0_1_r1_6 : Fin 16 → CBox := ![⟨⟨(-30924176053652663076181365661),(-30924176053652663073993066328)⟩,⟨(-53562244107131231955142051541),(-53562244107131231954444223520)⟩⟩,⟨⟨(-31076575182348133092885465817),(-31076575182348133090682182913)⟩,⟨(-53826207141061014058678902531),(-53826207141061014057970362117)⟩⟩,⟨⟨(-31223784711938343740985163303),(-31223784711938343738770583719)⟩,⟨(-54081181525669572949786967739),(-54081181525669572949073581855)⟩⟩,⟨⟨(-31366783346512185483162593251),(-31366783346512185480933795541)⟩,⟨(-54328862426164442316622643522),(-54328862426164442315898930984)⟩⟩,⟨⟨(-31504585086650592894713159934),(-31504585086650592892472335750)⟩,⟨(-54567542041455567446459651359),(-54567542041455567445728888530)⟩⟩,⟨⟨(-31638097566013635100290952431),(-31638097566013635098037465633)⟩,⟨(-54798792439156847762510896667),(-54798792439156847761771552796)⟩⟩,⟨⟨(-31766408054785126237524558180),(-31766408054785126235275986949)⟩,⟨(-55021032724853066348926477740),(-55021032724853066348208478928)⟩⟩,⟨⟨(-31890354391170951218307857087),(-31890354391170951216045780722)⟩,⟨(-55235714076885338226632246830),(-55235714076885338225903251076)⟩⟩,⟨⟨(-32009095923644769042904902982),(-32009095923644769040631380310)⟩,⟨(-55441380444098580457713311185),(-55441380444098580456976363998)⟩⟩,⟨⟨(-32123401852681396183832921252),(-32123401852681396181549245557)⟩,⟨(-55639364120796381277254277554),(-55639364120796381276511175407)⟩⟩,⟨⟨(-32232502525936830263528395639),(-32232502525936830261233893403)⟩,⟨(-55828332030014764087843966228),(-55828332030014764087093022030)⟩⟩,⟨⟨(-32337099553057724191761609327),(-32337099553057724189458600516)⟩,⟨(-56009499395308812176495758165),(-56009499395308812175740539850)⟩⟩,⟨⟨(-32436493307917857223075420878),(-32436493307917857220763254755)⟩,⟨(-56181654428681608615763341170),(-56181654428681608615002201303)⟩⟩,⟨⟨(-32531318751103864921480242651),(-32531318751103864919158089670)⟩,⟨(-56345896914130009942365838601),(-56345896914130009941596883530)⟩⟩,⟨⟨(-32620945410534091405559826738),(-32620945410534091403236377827)⟩,⟨(-56501134841975834455748518079),(-56501134841975834454986281059)⟩⟩,⟨⟨(-32705942439377387423228351680),(-32705942439377387420896475738)⟩,⟨(-56648354014424820479412954591),(-56648354014424820478644621226)⟩⟩]
noncomputable def column0_1_r1_7 : Fin 16 → CBox := ![⟨⟨(-32785747743509981349016910741),(-32785747743509981346677902366)⟩,⟨(-56786580855895959648998217123),(-56786580855895959648225510554)⟩⟩,⟨⟨(-32860865414590931774428526299),(-32860865414590931772081710761)⟩,⟨(-56916688478754413133076067452),(-56916688478754413132297350248)⟩⟩,⟨⟨(-32930801052341203474829639764),(-32930801052341203472479895678)⟩,⟨(-57037820556597615692545893352),(-57037820556597615691769097314)⟩⟩,⟨⟨(-32995994340909188939994542326),(-32995994340909188937638567273)⟩,⟨(-57150738644709865773402316455),(-57150738644709865772621247396)⟩⟩,⟨⟨(-33056017978152788409408638310),(-33056017978152788407049543752)⟩,⟨(-57254702634070863574285430856),(-57254702634070863573504961020)⟩⟩,⟨⟨(-33111247806102404779510483160),(-33111247806102404777145561464)⟩,⟨(-57350363502172886758503803643),(-57350363502172886757718763890)⟩⟩,⟨⟨(-33161323110387142481238059372),(-33161323110387142478869848788)⟩,⟨(-57437096473398523956135810595),(-57437096473398523955350081853)⟩⟩,⟨⟨(-33206556370521783192683288994),(-33206556370521783190312083676)⟩,⟨(-57515442778143701503650014865),(-57515442778143701502863622417)⟩⟩,⟨⟨(-33246653032290985853640496739),(-33246653032290985851266486600)⟩,⟨(-57584892233541865100732136144),(-57584892233541865099944895271)⟩⟩,⟨⟨(-33281862608866566225882722668),(-33281862608866566223505814664)⟩,⟨(-57645877009083757309594357106),(-57645877009083757308805617940)⟩⟩,⟨⟨(-33311956359174495041294188221),(-33311956359174495038915819622)⟩,⟨(-57698000913607381564052023818),(-57698000913607381563263764202)⟩⟩,⟨⟨(-33337121144716975242292506833),(-33337121144716975239912727227)⟩,⟨(-57741587600728532004062966020),(-57741587600728532003274778948)⟩⟩,⟨⟨(-33357193769420233717574084032),(-33357193769420233715194243335)⟩,⟨(-57776354406555837842118138313),(-57776354406555837841331852689)⟩⟩,⟨⟨(-33372298677811606174485428214),(-33372298677811606172106177037)⟩,⟨(-57802516875333368417352874889),(-57802516875333368416569120836)⟩⟩,⟨⟨(-33382338028223777528404141187),(-33382338028223777526026676478)⟩,⟨(-57819905540322236752020786394),(-57819905540322236751241130528)⟩⟩,⟨⟨(-33387374004052282217595804687),(-33387374004052282215221630275)⟩,⟨(-57828628106322895644837816066),(-57828628106322895644064362760)⟩⟩]
noncomputable def column0_1_r1_8 : Fin 16 → CBox := ![⟨⟨(-33387374004052282217595804687),(-33387374004052282215221630275)⟩,⟨(-57828628106322895644837816066),(-57828628106322895644064362760)⟩⟩,⟨⟨(-33382338028223777528404141187),(-33382338028223777526026676478)⟩,⟨(-57819905540322236752020786394),(-57819905540322236751241130528)⟩⟩,⟨⟨(-33372298677811606174485428214),(-33372298677811606172106177037)⟩,⟨(-57802516875333368417352874889),(-57802516875333368416569120836)⟩⟩,⟨⟨(-33357193769420233717574084032),(-33357193769420233715194243335)⟩,⟨(-57776354406555837842118138313),(-57776354406555837841331852689)⟩⟩,⟨⟨(-33337121144716975242292506833),(-33337121144716975239912727227)⟩,⟨(-57741587600728532004062966020),(-57741587600728532003274778948)⟩⟩,⟨⟨(-33311956359174495041294188221),(-33311956359174495038915819622)⟩,⟨(-57698000913607381564052023818),(-57698000913607381563263764202)⟩⟩,⟨⟨(-33281862608866566225882722668),(-33281862608866566223505814664)⟩,⟨(-57645877009083757309594357106),(-57645877009083757308805617940)⟩⟩,⟨⟨(-33246653032290985853640496739),(-33246653032290985851266486600)⟩,⟨(-57584892233541865100732136144),(-57584892233541865099944895271)⟩⟩,⟨⟨(-33206556370521783192683288994),(-33206556370521783190312083676)⟩,⟨(-57515442778143701503650014865),(-57515442778143701502863622417)⟩⟩,⟨⟨(-33161323110387142481238059372),(-33161323110387142478869848788)⟩,⟨(-57437096473398523956135810595),(-57437096473398523955350081853)⟩⟩,⟨⟨(-33111247806102404779510483160),(-33111247806102404777145561464)⟩,⟨(-57350363502172886758503803643),(-57350363502172886757718763890)⟩⟩,⟨⟨(-33056017978152788409408638310),(-33056017978152788407049543752)⟩,⟨(-57254702634070863574285430856),(-57254702634070863573504961020)⟩⟩,⟨⟨(-32995994340909188939994542326),(-32995994340909188937638567273)⟩,⟨(-57150738644709865773402316455),(-57150738644709865772621247396)⟩⟩,⟨⟨(-32930801052341203474829639764),(-32930801052341203472479895678)⟩,⟨(-57037820556597615692545893352),(-57037820556597615691769097314)⟩⟩,⟨⟨(-32860865414590931774428526299),(-32860865414590931772081710761)⟩,⟨(-56916688478754413133076067452),(-56916688478754413132297350248)⟩⟩,⟨⟨(-32785747743509981349016910741),(-32785747743509981346677902366)⟩,⟨(-56786580855895959648998217123),(-56786580855895959648225510554)⟩⟩]
noncomputable def column0_1_r1_9 : Fin 16 → CBox := ![⟨⟨(-32705942439377387423228351680),(-32705942439377387420896475738)⟩,⟨(-56648354014424820479412954591),(-56648354014424820478644621226)⟩⟩,⟨⟨(-32620945410534091405559826738),(-32620945410534091403236377827)⟩,⟨(-56501134841975834455748518079),(-56501134841975834454986281059)⟩⟩,⟨⟨(-32531318751103864921480242651),(-32531318751103864919158089670)⟩,⟨(-56345896914130009942365838601),(-56345896914130009941596883530)⟩⟩,⟨⟨(-32436493307917857223075420878),(-32436493307917857220763254755)⟩,⟨(-56181654428681608615763341170),(-56181654428681608615002201303)⟩⟩,⟨⟨(-32337099553057724191761609327),(-32337099553057724189458600516)⟩,⟨(-56009499395308812176495758165),(-56009499395308812175740539850)⟩⟩,⟨⟨(-32232502525936830263528395639),(-32232502525936830261233893403)⟩,⟨(-55828332030014764087843966228),(-55828332030014764087093022030)⟩⟩,⟨⟨(-32123401852681396183832921252),(-32123401852681396181549245557)⟩,⟨(-55639364120796381277254277554),(-55639364120796381276511175407)⟩⟩,⟨⟨(-32009095923644769042904902982),(-32009095923644769040631380310)⟩,⟨(-55441380444098580457713311185),(-55441380444098580456976363998)⟩⟩,⟨⟨(-31890354391170951218307857087),(-31890354391170951216045780722)⟩,⟨(-55235714076885338226632246830),(-55235714076885338225903251076)⟩⟩,⟨⟨(-31766408054785126237524558180),(-31766408054785126235275986949)⟩,⟨(-55021032724853066348926477740),(-55021032724853066348208478928)⟩⟩,⟨⟨(-31638097566013635100290952431),(-31638097566013635098037465633)⟩,⟨(-54798792439156847762510896667),(-54798792439156847761771552796)⟩⟩,⟨⟨(-31504585086650592894713159934),(-31504585086650592892472335750)⟩,⟨(-54567542041455567446459651359),(-54567542041455567445728888530)⟩⟩,⟨⟨(-31366783346512185483162593251),(-31366783346512185480933795541)⟩,⟨(-54328862426164442316622643522),(-54328862426164442315898930984)⟩⟩,⟨⟨(-31223784711938343740985163303),(-31223784711938343738770583719)⟩,⟨(-54081181525669572949786967739),(-54081181525669572949073581855)⟩⟩,⟨⟨(-31076575182348133092885465817),(-31076575182348133090682182913)⟩,⟨(-53826207141061014058678902531),(-53826207141061014057970362117)⟩⟩,⟨⟨(-30924176053652663076181365661),(-30924176053652663073993066328)⟩,⟨(-53562244107131231955142051541),(-53562244107131231954444223520)⟩⟩]
noncomputable def column0_1_r1_10 : Fin 16 → CBox := ![⟨⟨(-30767647905240686649495257051),(-30767647905240686647315823005)⟩,⟨(-53291129401267007107414159316),(-53291129401267007106716033608)⟩⟩,⟨⟨(-30605939563110598319101929127),(-30605939563110598316937075415)⟩,⟨(-53011042336689963311771836447),(-53011042336689963311082793783)⟩⟩,⟨⟨(-30440187623762200862393720773),(-30440187623762200860243298279)⟩,⟨(-52723951556285463928078905691),(-52723951556285463927398283437)⟩⟩,⟨⟨(-30269266911110177885258042844),(-30269266911110177883120827489)⟩,⟨(-52427908197906279507936229508),(-52427908197906279507261390617)⟩⟩,⟨⟨(-30094391611375639621658806304),(-30094391611375639619537679823)⟩,⟨(-52125015293777223035488198387),(-52125015293777223034823738714)⟩⟩,⟨⟨(-29914360872324529843829346659),(-29914360872324529841722939614)⟩,⟨(-51813192906816526530979412101),(-51813192906816526530322444166)⟩⟩,⟨⟨(-29730468187763879468528230817),(-29730468187763879466437110783)⟩,⟨(-51494681434017243235311566569),(-51494681434017243234662687244)⟩⟩,⟨⟨(-29541435202988933495292478720),(-29541435202988933493218227892)⟩,⟨(-51167266700080642776230929886),(-51167266700080642775592365587)⟩⟩,⟨⟨(-29348636593525162300957118574),(-29348636593525162298900200192)⟩,⟨(-50833329712860761290681542530),(-50833329712860761290053719046)⟩⟩,⟨⟨(-29150714511951410422012941897),(-29150714511951410419974553237)⟩,⟨(-50490518611635231140653922111),(-50490518611635231140038400838)⟩⟩,⟨⟨(-28949126858313515183077182820),(-28949126858313515181058947824)⟩,⟨(-50141358553355799567474302833),(-50141358553355799566873529965)⟩⟩,⟨⟨(-28742434125160893643580619310),(-28742434125160893641529591085)⟩,⟨(-49783356237980182973206906069),(-49783356237980182972528664388)⟩⟩,⟨⟨(-28532179662507527617694597112),(-28532179662507527615661537261)⟩,⟨(-49419184826146459997149373662),(-49419184826146459996481228673)⟩⟩,⟨⟨(-28316839943670277254842951463),(-28316839943670277252827891722)⟩,⟨(-49046205492232745528081358645),(-49046205492232745527422856787)⟩⟩,⟨⟨(-28098046192495536941608378795),(-28098046192495536939611865484)⟩,⟨(-48667243598819512573530478884),(-48667243598819512572882221011)⟩⟩,⟨⟨(-27874188295234711903457113622),(-27874188295234711901478686544)⟩,⟨(-48279510347088229801998055511),(-48279510347088229801358738124)⟩⟩]
noncomputable def column0_1_r1_11 : Fin 16 → CBox := ![⟨⟨(-27646987989670052253090526337),(-27646987989670052251130545258)⟩,⟨(-47885987874355065368993977978),(-47885987874355065368363889967)⟩⟩,⟨⟨(-27414745779588332835787574819),(-27414745779588332833845517253)⟩,⟨(-47483732566831442396404915060),(-47483732566831442395782647264)⟩⟩,⟨⟨(-27179276793229187799912810226),(-27179276793229187797990736907)⟩,⟨(-47075888318850660285530718245),(-47075888318850660284919517280)⟩⟩,⟨⟨(-26938789107485135129675858844),(-26938789107485135127771055622)⟩,⟨(-46659351428547303478816184505),(-46659351428547303478210847458)⟩⟩,⟨⟨(-26695194376888032120563423452),(-26695194376888032118679039653)⟩,⟨(-46237432978697068108974036841),(-46237432978697068108379707800)⟩⟩,⟨⟨(-26446604933591878657903083258),(-26446604933591878656038617574)⟩,⟨(-45806863432682867874288604156),(-45806863432682867873703915356)⟩⟩,⟨⟨(-26195032379608320407044041303),(-26195032379608320405201150697)⟩,⟨(-45371126987393480827533959144),(-45371126987393480826961482221)⟩⟩,⟨⟨(-25938489683322627375136987486),(-25938489683322627373307989844)⟩,⟨(-44926782003115948994341313377),(-44926782003115948993767245503)⟩⟩,⟨⟨(-25679092130460598066496228911),(-25679092130460598064688911091)⟩,⟨(-44477492262199880592846273778),(-44477492262199880592283816702)⟩⟩,⟨⟨(-25414749373705691728087170126),(-25414749373705691726301361840)⟩,⟨(-44019637176887561776183025390),(-44019637176887561775631389644)⟩⟩,⟨⟨(-25147684467739387133340767624),(-25147684467739387131574975927)⟩,⟨(-43557067190835317627156472899),(-43557067190835317626612800413)⟩⟩,⟨⟨(-24875699428374202214469580135),(-24875699428374202212726632626)⟩,⟨(-43085975283756196207661674540),(-43085975283756196207130370842)⟩⟩,⟨⟨(-24601129552458858921487545584),(-24601129552458858919766794339)⟩,⟨(-42610406308442939425489646545),(-42610406308442939424969330917)⟩⟩,⟨⟨(-24321664486771101360938904525),(-24321664486771101359240974038)⟩,⟨(-42126358615731169602531786816),(-42126358615731169602023051394)⟩⟩,⟨⟨(-24039756676364397077732973415),(-24039756676364397076059067204)⟩,⟨(-41638079965056263498400998171),(-41638079965056263497905683236)⟩⟩,⟨⟨(-23752978207657740001846046396),(-23752978207657740000197465857)⟩,⟨(-41141365086739532104734068703),(-41141365086739532104253941271)⟩⟩]
noncomputable def column0_1_r1_12 : Fin 16 → CBox := ![⟨⟨(-23463904064604503190781655821),(-23463904064604503189129188208)⟩,⟨(-40640673983816892126054185171),(-40640673983816892125538417715)⟩⟩,⟨⟨(-23169983067012150234766239622),(-23169983067012150233135448357)⟩,⟨(-40131587882575607149953069841),(-40131587882575607149445454822)⟩⟩,⟨⟨(-22873918673218157794977378037),(-22873918673218157793368666115)⟩,⟨(-39618789310212332441829061990),(-39618789310212332441330083075)⟩⟩,⟨⟨(-22573030150397963507650786622),(-22573030150397963506064095498)⟩,⟨(-39097635101273408362068638847),(-39097635101273408361577712220)⟩⟩,⟨⟨(-22270155981605558913479585702),(-22270155981605558911915255282)⟩,⟨(-38573041652624771531857821866),(-38573041652624771531375337697)⟩⟩,⟨⟨(-21962478939877190904608599454),(-21962478939877190903066190844)⟩,⟨(-38040129384028748564537051367),(-38040129384028748564061769183)⟩⟩,⟨⟨(-21652979780165887257472608013),(-21652979780165887255953954585)⟩,⟨(-37504061114508896151183794186),(-37504061114508896150718707268)⟩⟩,⟨⟨(-21338697095528772244069995702),(-21338697095528772242571456654)⟩,⟨(-36959707536778266307045598493),(-36959707536778266306583922435)⟩⟩,⟨⟨(-21022761953305465946062365892),(-21022761953305465944588155727)⟩,⟨(-36412491818551000530751701013),(-36412491818551000530300570303)⟩⟩,⟨⟨(-20702060231618653078725654112),(-20702060231618653077275089137)⟩,⟨(-35857020142514626975177233035),(-35857020142514626974734986823)⟩⟩,⟨⟨(-20379882258044908824862558866),(-20379882258044908823436500890)⟩,⟨(-35298991523205318832638188918),(-35298991523205318832206172275)⟩⟩,⟨⟨(-20052951687444352544862548176),(-20052951687444352543461467487)⟩,⟨(-34732731164377671475057805666),(-34732731164377671474636357896)⟩⟩,⟨⟨(-19724728098486747677851375998),(-19724728098486747676476863246)⟩,⟨(-34164231232060496729423159288),(-34164231232060496729014906175)⟩⟩,⟨⟨(-19391762292844942226773189275),(-19391762292844942225407757544)⟩,⟨(-33587517539505785758612989515),(-33587517539505785758187168614)⟩⟩,⟨⟨(-19057694296448717008934580850),(-19057694296448717007594909433)⟩,⟨(-33008894796564787080675412193),(-33008894796564787080260802663)⟩⟩,⟨⟨(-18718890128322294125839856546),(-18718890128322294124525944147)⟩,⟨(-32422068763553714649806156353),(-32422068763553714649402282334)⟩⟩]
noncomputable def column0_1_r1_13 : Fin 16 → CBox := ![⟨⟨(-18379182858626920877403735614),(-18379182858626920876115258656)⟩,⟨(-31833678512740825018528112239),(-31833678512740825018134322971)⟩⟩,⟨⟨(-18034740279655822664378048668),(-18034740279655822663113149945)⟩,⟨(-31237086465672827566898122916),(-31237086465672827566510728090)⟩⟩,⟨⟨(-17689602740734276711841190715),(-17689602740734276710603360819)⟩,⟨(-30639290712661429081100799909),(-30639290712661429080725775913)⟩⟩,⟨⟨(-17339724586802453971638216843),(-17339724586802453970426469302)⟩,⟨(-30033283973593107543696560467),(-30033283973593107543331724619)⟩⟩,⟨⟨(-16989369609173106074616120860),(-16989369609173106073432053644)⟩,⟨(-29426451351654419580346446218),(-29426451351654419579994518603)⟩⟩,⟨⟨(-16634261386743642867755712067),(-16634261386743642866588299855)⟩,⟨(-28811385868221119327860714024),(-28811385868221119327502122898)⟩⟩,⟨⟨(-16278905600962081267657470528),(-16278905600962081266516457326)⟩,⟨(-28195891592483892595054284973),(-28195891592483892594705882695)⟩⟩,⟨⟨(-15918775249752562215142452724),(-15918775249752562214028212544)⟩,⟨(-27572127526841381714569539261),(-27572127526841381714231496184)⟩⟩,⟨⟨(-15558639082871133558288778445),(-15558639082871133557201057448)⟩,⟨(-26948353388159643248255277229),(-26948353388159643247927153107)⟩⟩,⟨⟨(-15193696708276728728619651571),(-15193696708276728727557601883)⟩,⟨(-26316254653527300635008603027),(-26316254653527300634688448679)⟩⟩,⟨⟨(-14829004411061715034340598804),(-14829004411061715033305360617)⟩,⟨(-25684589065621887146325700266),(-25684589065621887146015515571)⟩⟩,⟨⟨(-14459461977215688468213152796),(-14459461977215688467197783495)⟩,⟨(-25044522794647908419130766374),(-25044522794647908418818041355)⟩⟩,⟨⟨(-14090441693045962458419706368),(-14090441693045962457432684290)⟩,⟨(-24405360913442437898403328068),(-24405360913442437898102799850)⟩⟩,⟨⟨(-13716512663740494236206183389),(-13716512663740494235246931129)⟩,⟨(-23757696836260455280462551672),(-23757696836260455280172729289)⟩⟩,⟨⟨(-13343396554569321851539941168),(-13343396554569321850607873060)⟩,⟨(-23111440778053568768128093279),(-23111440778053568767848043615)⟩⟩,⟨⟨(-12965295463818583364203171244),(-12965295463818583363299469731)⟩,⟨(-22456550478476078810124296761),(-22456550478476078809855569374)⟩⟩]
noncomputable def column0_1_r1_14 : Fin 16 → CBox := ![⟨⟨(-12588319915260722391276407051),(-12588319915260722390395354446)⟩,⟨(-21803609675162715196002880755),(-21803609675162715195735684870)⟩⟩,⟨⟨(-12206261841045965250303319765),(-12206261841045965249450240590)⟩,⟨(-21141865679180835035461911428),(-21141865679180835035204961140)⟩⟩,⟨⟨(-11825667778884814562247395165),(-11825667778884814561421447409)⟩,⟨(-20482657426458694502171191496),(-20482657426458694501923174796)⟩⟩,⟨⟨(-11439867680844907709407928259),(-11439867680844907708611350290)⟩,⟨(-19814432055088521803910472139),(-19814432055088521803674745394)⟩⟩,⟨⟨(-11055901047314695424087822138),(-11055901047314695423315113072)⟩,⟨(-19149382337403014456973134935),(-19149382337403014456740353679)⟩⟩,⟨⟨(-10666572908823690777097640184),(-10666572908823690776353321472)⟩,⟨(-18475046220720382158214659248),(-18475046220720382157992118715)⟩⟩,⟨⟨(-10279485372927895295064086069),(-10279485372927895294344948260)⟩,⟨(-17804590941572222815893222340),(-17804590941572222815675587656)⟩⟩,⟨⟨(-9886841054724459427093644857),(-9886841054724459426403459546)⟩,⟨(-17124511033140630493564409054),(-17124511033140630493357657135)⟩⟩,⟨⟨(-9496891073954188851229403341),(-9496891073954188850567570952)⟩,⟨(-16449097854036015171379216841),(-16449097854036015171182578625)⟩⟩,⟨⟨(-9101138730168082674014967765),(-9101138730168082673379484450)⟩,⟨(-15763634687384014009527883344),(-15763634687384014009337307828)⟩⟩,⟨⟨(-8708593155276932932933869376),(-8708593155276932932327349918)⟩,⟨(-15083725807386208899120902771),(-15083725807386208898941239571)⟩⟩,⟨⟨(-8309934963699564222466113031),(-8309934963699564221886553400)⟩,⟨(-14393229564720679228172547276),(-14393229564720679227999714046)⟩⟩,⟨⟨(-7915071511567247979887519778),(-7915071511567247979334651009)⟩,⟨(-13709306003575466157493902165),(-13709306003575466157327812518)⟩⟩,⟨⟨(-7513700288185479521977172773),(-7513700288185479521453706932)⟩,⟨(-13014110651982165855647013099),(-13014110651982165855491713696)⟩⟩,⟨⟨(-7116811458893626802477741022),(-7116811458893626801981592243)⟩,⟨(-12326679034692146071294909815),(-12326679034692146071147236068)⟩⟩,⟨⟨(-6712905375084154821982200235),(-6712905375084154821514003951)⟩,⟨(-11627093176047967493458144544),(-11627093176047967493318495329)⟩⟩]
noncomputable def column0_1_r1_15 : Fin 16 → CBox := ![⟨⟨(-6314304889329281698371852841),(-6314304889329281697931624554)⟩,⟨(-10936696882798892730012221848),(-10936696882798892729881154577)⟩⟩,⟨⟨(-5908018787060499828029020756),(-5908018787060499827617472228)⟩,⟨(-10232988711260237622342822082),(-10232988711260237622220801001)⟩⟩,⟨⟨(-5508052685234101318107272532),(-5508052685234101317724100648)⟩,⟨(-9540227101591648275840555648),(-9540227101591648275727687746)⟩⟩,⟨⟨(-5099502883647184281955289766),(-5099502883647184281600217804)⟩,⟨(-8832598087820924037354995945),(-8832598087820924037249943555)⟩⟩,⟨⟨(-4698569893355039727729822288),(-4698569893355039727402641524)⟩,⟨(-8138161778204410222065929123),(-8138161778204410221969092407)⟩⟩,⟨⟨(-4287805485929443700591551923),(-4287805485929443700293133943)⟩,⟨(-7426696954602355286453002859),(-7426696954602355286364908304)⟩⟩,⟨⟨(-3886397599776523265563463647),(-3886397599776523265293442760)⟩,⟨(-6731438101226673489701660262),(-6731438101226673489622610128)⟩⟩,⟨⟨(-3473340580412691300646393309),(-3473340580412691300404825533)⟩,⟨(-6016002357265554949028149829),(-6016002357265554948957076227)⟩⟩,⟨⟨(-3072133445990435320343374868),(-3072133445990435320129971389)⟩,⟨(-5321091216087091370830780200),(-5321091216087091370768367878)⟩⟩,⟨⟨(-2656435792071101113418620190),(-2656435792071101113234276570)⟩,⟨(-4601081758911620888558560415),(-4601081758911620888504911478)⟩⟩,⟨⟨(-2256524817754308918018828668),(-2256524817754308917862555955)⟩,⟨(-3908415632890564420164805757),(-3908415632890564420119785960)⟩⟩,⟨⟨(-1837153108049314193357202823),(-1837153108049314193230176446)⟩,⟨(-3182042524424487532206978126),(-3182042524424487532170677298)⟩⟩,⟨⟨(-1440842106367455813565551541),(-1440842106367455813466331653)⟩,⟨(-2495611733912994038218036795),(-2495611733912994038190267118)⟩⟩,⟨⟨(-1014414495963543606957205285),(-1014414495963543606887606003)⟩,⟨(-1757017446943231319935356364),(-1757017446943231319916248321)⟩⟩,⟨⟨(-629264447029517718491981547),(-629264447029517718449666377)⟩,⟨(-1089917993651859172640962474),(-1089917993651859172630596895)⟩⟩,⟨⟨(-178776584874023315354484384),(-178776584874023315342979216)⟩,⟨(-309650128205458016436368989),(-309650128205458016434319114)⟩⟩]
noncomputable def column0_1_r1 : Fin 16 → Fin 16 → CBox := ![column0_1_r1_0,column0_1_r1_1,column0_1_r1_2,column0_1_r1_3,column0_1_r1_4,column0_1_r1_5,column0_1_r1_6,column0_1_r1_7,column0_1_r1_8,column0_1_r1_9,column0_1_r1_10,column0_1_r1_11,column0_1_r1_12,column0_1_r1_13,column0_1_r1_14,column0_1_r1_15]
noncomputable def column0_1_r2_0 : Fin 16 → CBox := ![⟨⟨178776584874023315345043551,178776584874023315352420050⟩,⟨(-516083547009096694060614982),(-516083547009096694057198524)⟩⟩,⟨⟨629264447029517718456932497,629264447029517718484715427⟩,⟨(-1816529989419765287734937456),(-1816529989419765287717661492)⟩⟩,⟨⟨1014414495963543606899319452,1014414495963543606945491836⟩,⟨(-2928362411572052199892260607),(-2928362411572052199860413868)⟩⟩,⟨⟨1440842106367455813482969064,1440842106367455813548914130⟩,⟨(-4159352889854990063696727991),(-4159352889854990063650445197)⟩⟩,⟨⟨1837153108049314193251390063,1837153108049314193335989206⟩,⟨(-5303404207374145887011630210),(-5303404207374145886951128831)⟩⟩,⟨⟨2256524817754308917888612059,2256524817754308917992772564⟩,⟨(-6514026054817607366941342927),(-6514026054817607366866309934)⟩⟩,⟨⟨2656435792071101113264950449,2656435792071101113387946312⟩,⟨(-7668469598186034814264267358),(-7668469598186034814174852464)⟩⟩,⟨⟨3072133445990435320165445331,3072133445990435320307900926⟩,⟨(-8868485360145152284717966999),(-8868485360145152284613946464)⟩⟩,⟨⟨3473340580412691300444932216,3473340580412691300606286626⟩,⟨(-10026670595442591581713583048),(-10026670595442591581595127046)⟩⟩,⟨⟨3886397599776523265338319014,3886397599776523265518587393⟩,⟨(-11219063502044455816169433770),(-11219063502044455816037683548)⟩⟩,⟨⟨4287805485929443700342645256,4287805485929443700542040610⟩,⟨(-12377828257670592144088338098),(-12377828257670592143941513841)⟩⟩,⟨⟨4698569893355039727456895936,4698569893355039727675567876⟩,⟨(-13563602963674017036776548538),(-13563602963674017036615154012)⟩⟩,⟨⟨5099502883647184281659101791,5099502883647184281896405779⟩,⟨(-14720996813034873395591659908),(-14720996813034873395416572593)⟩⟩,⟨⟨5508052685234101317787702162,5508052685234101318043671018⟩,⟨(-15900378502652747126400926080),(-15900378502652747126212812910)⟩⟩,⟨⟨5908018787060499827685692153,5908018787060499827960800832⟩,⟨(-17054981185433729370571370137),(-17054981185433729370368001668)⟩⟩,⟨⟨6314304889329281698004535867,6314304889329281698298941529⟩,⟨(-18227828137998154550020369747),(-18227828137998154549801924296)⟩⟩]
noncomputable def column0_1_r2_1 : Fin 16 → CBox := ![⟨⟨6712905375084154821591517905,6712905375084154821904686281⟩,⟨(-19378488626746612489096907573),(-19378488626746612488864158882)⟩⟩,⟨⟨7116811458893626802063770103,7116811458893626802395563162⟩,⟨(-20544465057820243452158183025),(-20544465057820243451912060114)⟩⟩,⟨⟨7513700288185479521540467670,7513700288185479521890412036⟩,⟨(-21690184419970276426078355164),(-21690184419970276425819522827)⟩⟩,⟨⟨7915071511567247979426046382,7915071511567247979796124405⟩,⟨(-22848843339292443595823170274),(-22848843339292443595546354198)⟩⟩,⟨⟨8309934963699564221982508264,8309934963699564222370158167⟩,⟨(-23988715941201132046954245460),(-23988715941201132046666190077)⟩⟩,⟨⟨8708593155276932932427908090,8708593155276932932833311204⟩,⟨(-25139543012310348165201504618),(-25139543012310348164902065951)⟩⟩,⟨⟨9101138730168082673484575348,9101138730168082673909876867⟩,⟨(-26272724478973356682546472239),(-26272724478973356682228846381)⟩⟩,⟨⟨9496891073954188850677231605,9496891073954188851119742689⟩,⟨(-27415163090060025285632028068),(-27415163090060025285304297709)⟩⟩,⟨⟨9886841054724459426517622953,9886841054724459426979481450⟩,⟨(-28540851721901050822607348422),(-28540851721901050822262761892)⟩⟩,⟨⟨10279485372927895294463645533,10279485372927895294945388796⟩,⟨(-29674318235953704693155370567),(-29674318235953704692792646094)⟩⟩,⟨⟨10666572908823690776476488447,10666572908823690776974473209⟩,⟨(-30791743701200636930357765413),(-30791743701200636929986864525)⟩⟩,⟨⟨11055901047314695423442775621,11055901047314695423960159589⟩,⟨(-31915637229005024094955224892),(-31915637229005024094567256132)⟩⟩,⟨⟨11439867680844907708743446504,11439867680844907709275832045⟩,⟨(-33024053425147536339850786898),(-33024053425147536339457908990)⟩⟩,⟨⟨11825667778884814561557998458,11825667778884814562110844115⟩,⟨(-34137762377431157503618652492),(-34137762377431157503205291328)⟩⟩,⟨⟨12206261841045965249591186361,12206261841045965250162373993⟩,⟨(-35236442798634725059103185713),(-35236442798634725058674935234)⟩⟩,⟨⟨12588319915260722390540711843,12588319915260722391131049653⟩,⟨(-36339349458604525326671467925),(-36339349458604525326226141451)⟩⟩]
noncomputable def column0_1_r2_2 : Fin 16 → CBox := ![⟨⟨12965295463818583363449180068,12965295463818583364053460907⟩,⟨(-37427584130793464683540494601),(-37427584130793464683092615623)⟩⟩,⟨⟨13343396554569321850761949332,13343396554569321851385864897⟩,⟨(-38519067963422614613546822131),(-38519067963422614613080072692)⟩⟩,⟨⟨13716512663740494235405315775,13716512663740494236047798743⟩,⟨(-39596161393767425467437586120),(-39596161393767425466954548815)⟩⟩,⟨⟨14090441693045962457595386696,14090441693045962458257003962⟩,⟨(-40675601522404063164005546779),(-40675601522404063163504666417)⟩⟩,⟨⟨14459461977215688467364746980,14459461977215688468046189311⟩,⟨(-41740871324413180698551277289),(-41740871324413180698030068925)⟩⟩,⟨⟨14829004411061715033476591211,14829004411061715034169368210⟩,⟨(-42807648442703145243876167110),(-42807648442703145243359192619)⟩⟩,⟨⟨15193696708276728727733043580,15193696708276728728444209873⟩,⟨(-43860424422545501058347671712),(-43860424422545501057814081133)⟩⟩,⟨⟨15558639082871133557380713137,15558639082871133558109122756⟩,⟨(-44913922313599405413758795382),(-44913922313599405413211921845)⟩⟩,⟨⟨15918775249752562214212026728,15918775249752562214958638540⟩,⟨(-45953545878068969524282565434),(-45953545878068969523719160307)⟩⟩,⟨⟨16278905600962081266704429937,16278905600962081267469497918⟩,⟨(-46993152654139820991757141621),(-46993152654139820991176471158)⟩⟩,⟨⟨16634261386743642866780375761,16634261386743642867563636162⟩,⟨(-48018976447035198879767856707),(-48018976447035198879170204831)⟩⟩,⟨⟨16989369609173106073628229986,16989369609173106074419944517⟩,⟨(-49044085586090699300577410363),(-49044085586090699299990864339)⟩⟩,⟨⟨17339724586802453970626691195,17339724586802453971437994950⟩,⟨(-50055473289321845906160934112),(-50055473289321845905552874366)⟩⟩,⟨⟨17689602740734276710807622757,17689602740734276711636928777⟩,⟨(-51065484521102381801834666514),(-51065484521102381801209626522)⟩⟩,⟨⟨18034740279655822663321397188,18034740279655822664169801425⟩,⟨(-52061810776121379278163538194),(-52061810776121379277517880150)⟩⟩,⟨⟨18379182858626920876327483180,18379182858626920877191511090⟩,⟨(-53056130854568041697546853732),(-53056130854568041696890538285)⟩⟩]
noncomputable def column0_1_r2_3 : Fin 16 → CBox := ![⟨⟨18718890128322294124742091272,18718890128322294125623709421⟩,⟨(-54036781272589524416343593922),(-54036781272589524415670470557)⟩⟩,⟨⟨19057694296448717007814968731,19057694296448717008714521551⟩,⟨(-55014824660941311801125686987),(-55014824660941311800434671105)⟩⟩,⟨⟨19391762292844942225631674328,19391762292844942226549272491⟩,⟨(-55979195899176309597688315858),(-55979195899176309596978614357)⟩⟩,⟨⟨19724728098486747676704624787,19724728098486747677623614457⟩,⟨(-56940385386767494549038598812),(-56940385386767494548358176959)⟩⟩,⟨⟨20052951687444352543693019028,20052951687444352544630996635⟩,⟨(-57887885273962785791763009442),(-57887885273962785791060596493)⟩⟩,⟨⟨20379882258044908823671827500,20379882258044908824627232256⟩,⟨(-58831652538675531387730314863),(-58831652538675531387010287126)⟩⟩,⟨⟨20702060231618653077514135938,20702060231618653078486607311⟩,⟨(-59761700237524378291962055058),(-59761700237524378291224978038)⟩⟩,⟨⟨21022761953305465944830905673,21022761953305465945819615946⟩,⟨(-60687486364251667551252835021),(-60687486364251667550500950505)⟩⟩,⟨⟨21338697095528772242817854704,21338697095528772243823597652⟩,⟨(-61599512561297110511742664154),(-61599512561297110510973204058)⟩⟩,⟨⟨21652979780165887256203981659,21652979780165887257222580939⟩,⟨(-62506768524181493585306323643),(-62506768524181493584531178781)⟩⟩,⟨⟨21962478939877190903319791707,21962478939877190904354998591⟩,⟨(-63400215640047914274228418944),(-63400215640047914273436281973)⟩⟩,⟨⟨22270155981605558912172408893,22270155981605558913222432091⟩,⟨(-64288402754374619219763036442),(-64288402754374619218958896163)⟩⟩,⟨⟨22573030150397963506324746398,22573030150397963507390135721⟩,⟨(-65162725168789013936781064745),(-65162725168789013935962853700)⟩⟩,⟨⟨22873918673218157793632791378,22873918673218157794713252775⟩,⟨(-66031315517020554069715103316),(-66031315517020554068883471792)⟩⟩,⟨⟨23169983067012150233402992277,23169983067012150234498695703⟩,⟨(-66885979804292678583255116402),(-66885979804292678582409091370)⟩⟩,⟨⟨23463904064604503189400126034,23463904064604503190510717994⟩,⟨(-67734456639694820210090308617),(-67734456639694820209230696191)⟩⟩]
noncomputable def column0_1_r2_4 : Fin 16 → CBox := ![⟨⟨23752978207657740000471741625,23752978207657740001571770629⟩,⟨(-68568941811232553507890114505),(-68568941811232553507089902119)⟩⟩,⟨⟨24039756676364397076336654404,24039756676364397077455386215⟩,⟨(-69396799941760439164001663619),(-69396799941760439163176138727)⟩⟩,⟨⟨24321664486771101359521816428,24321664486771101360658062134⟩,⟨(-70210597692885282670886311360),(-70210597692885282670038418990)⟩⟩,⟨⟨24601129552458858920050863715,24601129552458858921203476209⟩,⟨(-71017343847404899042482744242),(-71017343847404899041615551529)⟩⟩,⟨⟨24875699428374202213013872461,24875699428374202214182340300⟩,⟨(-71809958806260327012769457566),(-71809958806260327011883951404)⟩⟩,⟨⟨25147684467739387131865356375,25147684467739387133050387176⟩,⟨(-72595111984725529378594121498),(-72595111984725529377688000688)⟩⟩,⟨⟨25414749373705691726594826088,25414749373705691727793705878⟩,⟨(-73366061961479269626971708983),(-73366061961479269626052316073)⟩⟩,⟨⟨25679092130460598064985427706,25679092130460598066199712296⟩,⟨(-74129153770333134321410456297),(-74129153770333134320473027837)⟩⟩,⟨⟨25938489683322627373607501724,25938489683322627374837475606⟩,⟨(-74877970005193248323902188961),(-74877970005193248322945409172)⟩⟩,⟨⟨26195032379608320405503624877,26195032379608320406741567123⟩,⟨(-75618544978989134712556598574),(-75618544978989134711602470369)⟩⟩,⟨⟨26446604933591878656343996663,26446604933591878657597704169⟩,⟨(-76344772387804779790481006927),(-76344772387804779789506525593)⟩⟩,⟨⟨26695194376888032118987289206,26695194376888032120255173898⟩,⟨(-77062388297828446848290061402),(-77062388297828446847299513000)⟩⟩,⟨⟨26938789107485135128082117965,26938789107485135129364796501⟩,⟨(-77765585714245505798026974174),(-77765585714245505797018079097)⟩⟩,⟨⟨27179276793229187798304576163,27179276793229187799598970971⟩,⟨(-78459813864751100475884530408),(-78459813864751100474865862133)⟩⟩,⟨⟨27414745779588332834162075470,27414745779588332835471016601⟩,⟨(-79139554278052403994008191766),(-79139554278052403992971078774)⟩⟩,⟨⟨27646987989670052251449785177,27646987989670052252771286418⟩,⟨(-79809979790591775614989963296),(-79809979790591775613939816612)⟩⟩]
noncomputable def column0_1_r2_5 : Fin 16 → CBox := ![⟨⟨27874188295234711901800549946,27874188295234711903135250219⟩,⟨(-80465850578480383003330092519),(-80465850578480383002264563541)⟩⟩,⟨⟨28098046192495536939936313775,28098046192495536941283930505⟩,⟨(-81112072664699187622550798139),(-81112072664699187621470368352)⟩⟩,⟨⟨28316839943670277253154866425,28316839943670277254515976760⟩,⟨(-81743675820387909213468931074),(-81743675820387909212371427979)⟩⟩,⟨⟨28532179662507527615990998494,28532179662507527617365135880⟩,⟨(-82365308043577433328582289436),(-82365308043577433327468714456)⟩⟩,⟨⟨28742434125160893641861480127,28742434125160893643248730269⟩,⟨(-82972260396633638288678176781),(-82972260396633638287547773981)⟩⟩,⟨⟨28949126858313515181393223547,28949126858313515182742907096⟩,⟨(-83568930922259665945790504721),(-83568930922259665944789216608)⟩⟩,⟨⟨29150714511951410420311156694,29150714511951410421676338440⟩,⟨(-84150864352725385234423203519),(-84150864352725385233397334731)⟩⟩,⟨⟨29348636593525162299239089057,29348636593525162300618229709⟩,⟨(-84722216188101268817802570883),(-84722216188101268816756198410)⟩⟩,⟨⟨29541435202988933493559343004,29541435202988933494951363608⟩,⟨(-85278777833467737960384883144),(-85278777833467737959320609312)⟩⟩,⟨⟨29730468187763879466780408659,29730468187763879468184932941⟩,⟨(-85824469056695405392185944281),(-85824469056695405391104478741)⟩⟩,⟨⟨29914360872324529842068360900,29914360872324529843483925373⟩,⟨(-86355321511360877551632353502),(-86355321511360877550537406944)⟩⟩,⟨⟨30094391611375639619885179925,30094391611375639621311306202⟩,⟨(-86875025489628705059146997311),(-86875025489628705058039564524)⟩⟩,⟨⟨30269266911110177883470346877,30269266911110177884908523456⟩,⟨(-87379846996510465846560382513),(-87379846996510465845435651029)⟩⟩,⟨⟨30440187623762200860594791290,30440187623762200862042227763⟩,⟨(-87873252593809106546798176151),(-87873252593809106545663805728)⟩⟩,⟨⟨30605939563110598317290482364,30605939563110598318748522178⟩,⟨(-88351737227816605519619727411),(-88351737227816605518471322972)⟩⟩,⟨⟨30767647905240686647671097201,30767647905240686649139982855⟩,⟨(-88818549002111678512356932192),(-88818549002111678511193389348)⟩⟩]
noncomputable def column0_1_r2_6 : Fin 16 → CBox := ![⟨⟨30924176053652663074350147956,30924176053652663075824284034⟩,⟨(-89270406845218719925236752568),(-89270406845218719924073705867)⟩⟩,⟨⟨31076575182348133091041024294,31076575182348133092526624436⟩,⟨(-89710345235101690097798170885),(-89710345235101690096617270196)⟩⟩,⟨⟨31223784711938343739131124929,31223784711938343740624622092⟩,⟨(-90135302542782621582978279564),(-90135302542782621581789303092)⟩⟩,⟨⟨31366783346512185481295987957,31366783346512185482800400835⟩,⟨(-90548104043607403861037739204),(-90548104043607403859831551640)⟩⟩,⟨⟨31504585086650592892836119363,31504585086650592894349376320⟩,⟨(-90945903402425945744099418931),(-90945903402425945742881480884)⟩⟩,⟨⟨31638097566013635098402790916,31638097566013635099925627148⟩,⟨(-91331320731928079604184827779),(-91331320731928079602952587994)⟩⟩,⟨⟨31766408054785126235642793834,31766408054785126237157751296⟩,⟨(-91701721208088443914877462899),(-91701721208088443913680798214)⟩⟩,⟨⟨31890354391170951216414018816,31890354391170951217939618993⟩,⟨(-92059523461475563711053744716),(-92059523461475563709838751793)⟩⟩,⟨⟨32009095923644769041000989513,32009095923644769042535293779⟩,⟨(-92402300740164300762855518641),(-92402300740164300761627273330)⟩⟩,⟨⟨32123401852681396181920174651,32123401852681396183461992158⟩,⟨(-92732273534660635462090462589),(-92732273534660635460851959013)⟩⟩,⟨⟨32232502525936830261606082283,32232502525936830263156206759⟩,⟨(-93047220050024606813073277046),(-93047220050024606811821703384)⟩⟩,⟨⟨32337099553057724189831997179,32337099553057724191388212665⟩,⟨(-93349165658848020294159596942),(-93349165658848020292900899750)⟩⟩,⟨⟨32436493307917857221137799118,32436493307917857222700876515⟩,⟨(-93636090714469347692938901950),(-93636090714469347691670335505)⟩⟩,⟨⟨32531318751103864919533728983,32531318751103864921104603339⟩,⟨(-93909828190216683237276397667),(-93909828190216683235994805884)⟩⟩,⟨⟨32620945410534091403613052060,32620945410534091405183152505⟩,⟨(-94168558069959724092914196798),(-94168558069959724091643801766)⟩⟩,⟨⟨32705942439377387421274131431,32705942439377387422850695987⟩,⟨(-94413923357374700799021590985),(-94413923357374700797741035377)⟩⟩]
noncomputable def column0_1_r2_7 : Fin 16 → CBox := ![⟨⟨32785747743509981347056479572,32785747743509981348638333535⟩,⟨(-94644301426493266081663695205),(-94644301426493266080375850924)⟩⟩,⟨⟨32860865414590931772461155351,32860865414590931774049081709⟩,⟨(-94861147464590688555126779087),(-94861147464590688553828917080)⟩⟩,⟨⟨32930801052341203472860147815,32930801052341203474449387627⟩,⟨(-95063034260996026154243155586),(-95063034260996026152948495524)⟩⟩,⟨⟨32995994340909188938019572197,32995994340909188939613537402⟩,⟨(-95251231074516442955670527425),(-95251231074516442954368745661)⟩⟩,⟨⟨33056017978152788407431241770,33056017978152788409026940293⟩,⟨(-95424504390118105957142384760),(-95424504390118105955841601700)⟩⟩,⟨⟨33111247806102404777527897221,33111247806102404779128147404⟩,⟨(-95583939170288144597506339404),(-95583939170288144596197939817)⟩⟩,⟨⟨33161323110387142479252762765,33161323110387142480855145395⟩,⟨(-95728494122330873260226350991),(-95728494122330873258916803089)⟩⟩,⟨⟨33206556370521783190695519961,33206556370521783192299852709⟩,⟨(-95859071296906169172750024775),(-95859071296906169171439370696)⟩⟩,⟨⟨33246653032290985851650385882,33246653032290985853256597457⟩,⟨(-95974820389236441834553560239),(-95974820389236441833241492118)⟩⟩,⟨⟨33281862608866566223890120511,33281862608866566225498416821⟩,⟨(-96076461681806262182657261844),(-96076461681806262181342696567)⟩⟩,⟨⟨33311956359174495039300472962,33311956359174495040909534882⟩,⟨(-96163334856012302606753373030),(-96163334856012302605439607004)⟩⟩,⟨⟨33337121144716975240297671144,33337121144716975241907562915⟩,⟨(-96235979334547553340104943367),(-96235979334547553338791298247)⟩⟩,⟨⟨33357193769420233715579419031,33357193769420233717188908336⟩,⟨(-96293924010926396403530230522),(-96293924010926396402219754483)⟩⟩,⟨⟨33372298677811606172491527150,33372298677811606174100078101⟩,⟨(-96337528125555614028921458148),(-96337528125555614027615201393)⟩⟩,⟨⟨33382338028223777526412142514,33382338028223777528018675150⟩,⟨(-96366509233870394586701310657),(-96366509233870394585401884214)⟩⟩,⟨⟨33387374004052282215607154463,33387374004052282217210280500⟩,⟨(-96381046843871492741396360109),(-96381046843871492740107271266)⟩⟩]
noncomputable def column0_1_r2_8 : Fin 16 → CBox := ![⟨⟨33387374004052282215607154463,33387374004052282217210280500⟩,⟨(-96381046843871492741396360109),(-96381046843871492740107271266)⟩⟩,⟨⟨33382338028223777526412142514,33382338028223777528018675150⟩,⟨(-96366509233870394586701310657),(-96366509233870394585401884214)⟩⟩,⟨⟨33372298677811606172491527150,33372298677811606174100078101⟩,⟨(-96337528125555614028921458148),(-96337528125555614027615201393)⟩⟩,⟨⟨33357193769420233715579419031,33357193769420233717188908336⟩,⟨(-96293924010926396403530230522),(-96293924010926396402219754483)⟩⟩,⟨⟨33337121144716975240297671144,33337121144716975241907562915⟩,⟨(-96235979334547553340104943367),(-96235979334547553338791298247)⟩⟩,⟨⟨33311956359174495039300472962,33311956359174495040909534882⟩,⟨(-96163334856012302606753373030),(-96163334856012302605439607004)⟩⟩,⟨⟨33281862608866566223890120511,33281862608866566225498416821⟩,⟨(-96076461681806262182657261844),(-96076461681806262181342696567)⟩⟩,⟨⟨33246653032290985851650385882,33246653032290985853256597457⟩,⟨(-95974820389236441834553560239),(-95974820389236441833241492118)⟩⟩,⟨⟨33206556370521783190695519961,33206556370521783192299852709⟩,⟨(-95859071296906169172750024775),(-95859071296906169171439370696)⟩⟩,⟨⟨33161323110387142479252762765,33161323110387142480855145395⟩,⟨(-95728494122330873260226350991),(-95728494122330873258916803089)⟩⟩,⟨⟨33111247806102404777527897221,33111247806102404779128147404⟩,⟨(-95583939170288144597506339404),(-95583939170288144596197939817)⟩⟩,⟨⟨33056017978152788407431241770,33056017978152788409026940293⟩,⟨(-95424504390118105957142384760),(-95424504390118105955841601700)⟩⟩,⟨⟨32995994340909188938019572197,32995994340909188939613537402⟩,⟨(-95251231074516442955670527425),(-95251231074516442954368745661)⟩⟩,⟨⟨32930801052341203472860147815,32930801052341203474449387627⟩,⟨(-95063034260996026154243155586),(-95063034260996026152948495524)⟩⟩,⟨⟨32860865414590931772461155351,32860865414590931774049081709⟩,⟨(-94861147464590688555126779087),(-94861147464590688553828917080)⟩⟩,⟨⟨32785747743509981347056479572,32785747743509981348638333535⟩,⟨(-94644301426493266081663695205),(-94644301426493266080375850924)⟩⟩]
noncomputable def column0_1_r2_9 : Fin 16 → CBox := ![⟨⟨32705942439377387421274131431,32705942439377387422850695987⟩,⟨(-94413923357374700799021590985),(-94413923357374700797741035377)⟩⟩,⟨⟨32620945410534091403613052060,32620945410534091405183152505⟩,⟨(-94168558069959724092914196798),(-94168558069959724091643801766)⟩⟩,⟨⟨32531318751103864919533728983,32531318751103864921104603339⟩,⟨(-93909828190216683237276397667),(-93909828190216683235994805884)⟩⟩,⟨⟨32436493307917857221137799118,32436493307917857222700876515⟩,⟨(-93636090714469347692938901950),(-93636090714469347691670335505)⟩⟩,⟨⟨32337099553057724189831997179,32337099553057724191388212665⟩,⟨(-93349165658848020294159596942),(-93349165658848020292900899750)⟩⟩,⟨⟨32232502525936830261606082283,32232502525936830263156206759⟩,⟨(-93047220050024606813073277046),(-93047220050024606811821703384)⟩⟩,⟨⟨32123401852681396181920174651,32123401852681396183461992158⟩,⟨(-92732273534660635462090462589),(-92732273534660635460851959013)⟩⟩,⟨⟨32009095923644769041000989513,32009095923644769042535293779⟩,⟨(-92402300740164300762855518641),(-92402300740164300761627273330)⟩⟩,⟨⟨31890354391170951216414018816,31890354391170951217939618993⟩,⟨(-92059523461475563711053744716),(-92059523461475563709838751793)⟩⟩,⟨⟨31766408054785126235642793834,31766408054785126237157751296⟩,⟨(-91701721208088443914877462899),(-91701721208088443913680798214)⟩⟩,⟨⟨31638097566013635098402790916,31638097566013635099925627148⟩,⟨(-91331320731928079604184827779),(-91331320731928079602952587994)⟩⟩,⟨⟨31504585086650592892836119363,31504585086650592894349376320⟩,⟨(-90945903402425945744099418931),(-90945903402425945742881480884)⟩⟩,⟨⟨31366783346512185481295987957,31366783346512185482800400835⟩,⟨(-90548104043607403861037739204),(-90548104043607403859831551640)⟩⟩,⟨⟨31223784711938343739131124929,31223784711938343740624622092⟩,⟨(-90135302542782621582978279564),(-90135302542782621581789303092)⟩⟩,⟨⟨31076575182348133091041024294,31076575182348133092526624436⟩,⟨(-89710345235101690097798170885),(-89710345235101690096617270196)⟩⟩,⟨⟨30924176053652663074350147956,30924176053652663075824284034⟩,⟨(-89270406845218719925236752568),(-89270406845218719924073705867)⟩⟩]
noncomputable def column0_1_r2_10 : Fin 16 → CBox := ![⟨⟨30767647905240686647671097201,30767647905240686649139982855⟩,⟨(-88818549002111678512356932192),(-88818549002111678511193389348)⟩⟩,⟨⟨30605939563110598317290482364,30605939563110598318748522178⟩,⟨(-88351737227816605519619727411),(-88351737227816605518471322972)⟩⟩,⟨⟨30440187623762200860594791290,30440187623762200862042227763⟩,⟨(-87873252593809106546798176151),(-87873252593809106545663805728)⟩⟩,⟨⟨30269266911110177883470346877,30269266911110177884908523456⟩,⟨(-87379846996510465846560382513),(-87379846996510465845435651029)⟩⟩,⟨⟨30094391611375639619885179925,30094391611375639621311306202⟩,⟨(-86875025489628705059146997311),(-86875025489628705058039564524)⟩⟩,⟨⟨29914360872324529842068360900,29914360872324529843483925373⟩,⟨(-86355321511360877551632353502),(-86355321511360877550537406944)⟩⟩,⟨⟨29730468187763879466780408659,29730468187763879468184932941⟩,⟨(-85824469056695405392185944281),(-85824469056695405391104478741)⟩⟩,⟨⟨29541435202988933493559343004,29541435202988933494951363608⟩,⟨(-85278777833467737960384883144),(-85278777833467737959320609312)⟩⟩,⟨⟨29348636593525162299239089057,29348636593525162300618229709⟩,⟨(-84722216188101268817802570883),(-84722216188101268816756198410)⟩⟩,⟨⟨29150714511951410420311156694,29150714511951410421676338440⟩,⟨(-84150864352725385234423203519),(-84150864352725385233397334731)⟩⟩,⟨⟨28949126858313515181393223547,28949126858313515182742907096⟩,⟨(-83568930922259665945790504721),(-83568930922259665944789216608)⟩⟩,⟨⟨28742434125160893641861480127,28742434125160893643248730269⟩,⟨(-82972260396633638288678176781),(-82972260396633638287547773981)⟩⟩,⟨⟨28532179662507527615990998494,28532179662507527617365135880⟩,⟨(-82365308043577433328582289436),(-82365308043577433327468714456)⟩⟩,⟨⟨28316839943670277253154866425,28316839943670277254515976760⟩,⟨(-81743675820387909213468931074),(-81743675820387909212371427979)⟩⟩,⟨⟨28098046192495536939936313775,28098046192495536941283930505⟩,⟨(-81112072664699187622550798139),(-81112072664699187621470368352)⟩⟩,⟨⟨27874188295234711901800549946,27874188295234711903135250219⟩,⟨(-80465850578480383003330092519),(-80465850578480383002264563541)⟩⟩]
noncomputable def column0_1_r2_11 : Fin 16 → CBox := ![⟨⟨27646987989670052251449785177,27646987989670052252771286418⟩,⟨(-79809979790591775614989963296),(-79809979790591775613939816612)⟩⟩,⟨⟨27414745779588332834162075470,27414745779588332835471016601⟩,⟨(-79139554278052403994008191766),(-79139554278052403992971078774)⟩⟩,⟨⟨27179276793229187798304576163,27179276793229187799598970971⟩,⟨(-78459813864751100475884530408),(-78459813864751100474865862133)⟩⟩,⟨⟨26938789107485135128082117965,26938789107485135129364796501⟩,⟨(-77765585714245505798026974174),(-77765585714245505797018079097)⟩⟩,⟨⟨26695194376888032118987289206,26695194376888032120255173898⟩,⟨(-77062388297828446848290061402),(-77062388297828446847299513000)⟩⟩,⟨⟨26446604933591878656343996663,26446604933591878657597704169⟩,⟨(-76344772387804779790481006927),(-76344772387804779789506525593)⟩⟩,⟨⟨26195032379608320405503624877,26195032379608320406741567123⟩,⟨(-75618544978989134712556598574),(-75618544978989134711602470369)⟩⟩,⟨⟨25938489683322627373607501724,25938489683322627374837475606⟩,⟨(-74877970005193248323902188961),(-74877970005193248322945409172)⟩⟩,⟨⟨25679092130460598064985427706,25679092130460598066199712296⟩,⟨(-74129153770333134321410456297),(-74129153770333134320473027837)⟩⟩,⟨⟨25414749373705691726594826088,25414749373705691727793705878⟩,⟨(-73366061961479269626971708983),(-73366061961479269626052316073)⟩⟩,⟨⟨25147684467739387131865356375,25147684467739387133050387176⟩,⟨(-72595111984725529378594121498),(-72595111984725529377688000688)⟩⟩,⟨⟨24875699428374202213013872461,24875699428374202214182340300⟩,⟨(-71809958806260327012769457566),(-71809958806260327011883951404)⟩⟩,⟨⟨24601129552458858920050863715,24601129552458858921203476209⟩,⟨(-71017343847404899042482744242),(-71017343847404899041615551529)⟩⟩,⟨⟨24321664486771101359521816428,24321664486771101360658062134⟩,⟨(-70210597692885282670886311360),(-70210597692885282670038418990)⟩⟩,⟨⟨24039756676364397076336654404,24039756676364397077455386215⟩,⟨(-69396799941760439164001663619),(-69396799941760439163176138727)⟩⟩,⟨⟨23752978207657740000471741625,23752978207657740001571770629⟩,⟨(-68568941811232553507890114505),(-68568941811232553507089902119)⟩⟩]
noncomputable def column0_1_r2_12 : Fin 16 → CBox := ![⟨⟨23463904064604503189400126034,23463904064604503190510717994⟩,⟨(-67734456639694820210090308617),(-67734456639694820209230696191)⟩⟩,⟨⟨23169983067012150233402992277,23169983067012150234498695703⟩,⟨(-66885979804292678583255116402),(-66885979804292678582409091370)⟩⟩,⟨⟨22873918673218157793632791378,22873918673218157794713252775⟩,⟨(-66031315517020554069715103316),(-66031315517020554068883471792)⟩⟩,⟨⟨22573030150397963506324746398,22573030150397963507390135721⟩,⟨(-65162725168789013936781064745),(-65162725168789013935962853700)⟩⟩,⟨⟨22270155981605558912172408893,22270155981605558913222432091⟩,⟨(-64288402754374619219763036442),(-64288402754374619218958896163)⟩⟩,⟨⟨21962478939877190903319791707,21962478939877190904354998591⟩,⟨(-63400215640047914274228418944),(-63400215640047914273436281973)⟩⟩,⟨⟨21652979780165887256203981659,21652979780165887257222580939⟩,⟨(-62506768524181493585306323643),(-62506768524181493584531178781)⟩⟩,⟨⟨21338697095528772242817854704,21338697095528772243823597652⟩,⟨(-61599512561297110511742664154),(-61599512561297110510973204058)⟩⟩,⟨⟨21022761953305465944830905673,21022761953305465945819615946⟩,⟨(-60687486364251667551252835021),(-60687486364251667550500950505)⟩⟩,⟨⟨20702060231618653077514135938,20702060231618653078486607311⟩,⟨(-59761700237524378291962055058),(-59761700237524378291224978038)⟩⟩,⟨⟨20379882258044908823671827500,20379882258044908824627232256⟩,⟨(-58831652538675531387730314863),(-58831652538675531387010287126)⟩⟩,⟨⟨20052951687444352543693019028,20052951687444352544630996635⟩,⟨(-57887885273962785791763009442),(-57887885273962785791060596493)⟩⟩,⟨⟨19724728098486747676704624787,19724728098486747677623614457⟩,⟨(-56940385386767494549038598812),(-56940385386767494548358176959)⟩⟩,⟨⟨19391762292844942225631674328,19391762292844942226549272491⟩,⟨(-55979195899176309597688315858),(-55979195899176309596978614357)⟩⟩,⟨⟨19057694296448717007814968731,19057694296448717008714521551⟩,⟨(-55014824660941311801125686987),(-55014824660941311800434671105)⟩⟩,⟨⟨18718890128322294124742091272,18718890128322294125623709421⟩,⟨(-54036781272589524416343593922),(-54036781272589524415670470557)⟩⟩]
noncomputable def column0_1_r2_13 : Fin 16 → CBox := ![⟨⟨18379182858626920876327483180,18379182858626920877191511090⟩,⟨(-53056130854568041697546853732),(-53056130854568041696890538285)⟩⟩,⟨⟨18034740279655822663321397188,18034740279655822664169801425⟩,⟨(-52061810776121379278163538194),(-52061810776121379277517880150)⟩⟩,⟨⟨17689602740734276710807622757,17689602740734276711636928777⟩,⟨(-51065484521102381801834666514),(-51065484521102381801209626522)⟩⟩,⟨⟨17339724586802453970626691195,17339724586802453971437994950⟩,⟨(-50055473289321845906160934112),(-50055473289321845905552874366)⟩⟩,⟨⟨16989369609173106073628229986,16989369609173106074419944517⟩,⟨(-49044085586090699300577410363),(-49044085586090699299990864339)⟩⟩,⟨⟨16634261386743642866780375761,16634261386743642867563636162⟩,⟨(-48018976447035198879767856707),(-48018976447035198879170204831)⟩⟩,⟨⟨16278905600962081266704429937,16278905600962081267469497918⟩,⟨(-46993152654139820991757141621),(-46993152654139820991176471158)⟩⟩,⟨⟨15918775249752562214212026728,15918775249752562214958638540⟩,⟨(-45953545878068969524282565434),(-45953545878068969523719160307)⟩⟩,⟨⟨15558639082871133557380713137,15558639082871133558109122756⟩,⟨(-44913922313599405413758795382),(-44913922313599405413211921845)⟩⟩,⟨⟨15193696708276728727733043580,15193696708276728728444209873⟩,⟨(-43860424422545501058347671712),(-43860424422545501057814081133)⟩⟩,⟨⟨14829004411061715033476591211,14829004411061715034169368210⟩,⟨(-42807648442703145243876167110),(-42807648442703145243359192619)⟩⟩,⟨⟨14459461977215688467364746980,14459461977215688468046189311⟩,⟨(-41740871324413180698551277289),(-41740871324413180698030068925)⟩⟩,⟨⟨14090441693045962457595386696,14090441693045962458257003962⟩,⟨(-40675601522404063164005546779),(-40675601522404063163504666417)⟩⟩,⟨⟨13716512663740494235405315775,13716512663740494236047798743⟩,⟨(-39596161393767425467437586120),(-39596161393767425466954548815)⟩⟩,⟨⟨13343396554569321850761949332,13343396554569321851385864897⟩,⟨(-38519067963422614613546822131),(-38519067963422614613080072692)⟩⟩,⟨⟨12965295463818583363449180068,12965295463818583364053460907⟩,⟨(-37427584130793464683540494601),(-37427584130793464683092615623)⟩⟩]
noncomputable def column0_1_r2_14 : Fin 16 → CBox := ![⟨⟨12588319915260722390540711843,12588319915260722391131049653⟩,⟨(-36339349458604525326671467925),(-36339349458604525326226141451)⟩⟩,⟨⟨12206261841045965249591186361,12206261841045965250162373993⟩,⟨(-35236442798634725059103185713),(-35236442798634725058674935234)⟩⟩,⟨⟨11825667778884814561557998458,11825667778884814562110844115⟩,⟨(-34137762377431157503618652492),(-34137762377431157503205291328)⟩⟩,⟨⟨11439867680844907708743446504,11439867680844907709275832045⟩,⟨(-33024053425147536339850786898),(-33024053425147536339457908990)⟩⟩,⟨⟨11055901047314695423442775621,11055901047314695423960159589⟩,⟨(-31915637229005024094955224892),(-31915637229005024094567256132)⟩⟩,⟨⟨10666572908823690776476488447,10666572908823690776974473209⟩,⟨(-30791743701200636930357765413),(-30791743701200636929986864525)⟩⟩,⟨⟨10279485372927895294463645533,10279485372927895294945388796⟩,⟨(-29674318235953704693155370567),(-29674318235953704692792646094)⟩⟩,⟨⟨9886841054724459426517622953,9886841054724459426979481450⟩,⟨(-28540851721901050822607348422),(-28540851721901050822262761892)⟩⟩,⟨⟨9496891073954188850677231605,9496891073954188851119742689⟩,⟨(-27415163090060025285632028068),(-27415163090060025285304297709)⟩⟩,⟨⟨9101138730168082673484575348,9101138730168082673909876867⟩,⟨(-26272724478973356682546472239),(-26272724478973356682228846381)⟩⟩,⟨⟨8708593155276932932427908090,8708593155276932932833311204⟩,⟨(-25139543012310348165201504618),(-25139543012310348164902065951)⟩⟩,⟨⟨8309934963699564221982508264,8309934963699564222370158167⟩,⟨(-23988715941201132046954245460),(-23988715941201132046666190077)⟩⟩,⟨⟨7915071511567247979426046382,7915071511567247979796124405⟩,⟨(-22848843339292443595823170274),(-22848843339292443595546354198)⟩⟩,⟨⟨7513700288185479521540467670,7513700288185479521890412036⟩,⟨(-21690184419970276426078355164),(-21690184419970276425819522827)⟩⟩,⟨⟨7116811458893626802063770103,7116811458893626802395563162⟩,⟨(-20544465057820243452158183025),(-20544465057820243451912060114)⟩⟩,⟨⟨6712905375084154821591517905,6712905375084154821904686281⟩,⟨(-19378488626746612489096907573),(-19378488626746612488864158882)⟩⟩]
noncomputable def column0_1_r2_15 : Fin 16 → CBox := ![⟨⟨6314304889329281698004535867,6314304889329281698298941529⟩,⟨(-18227828137998154550020369747),(-18227828137998154549801924296)⟩⟩,⟨⟨5908018787060499827685692153,5908018787060499827960800832⟩,⟨(-17054981185433729370571370137),(-17054981185433729370368001668)⟩⟩,⟨⟨5508052685234101317787702162,5508052685234101318043671018⟩,⟨(-15900378502652747126400926080),(-15900378502652747126212812910)⟩⟩,⟨⟨5099502883647184281659101791,5099502883647184281896405779⟩,⟨(-14720996813034873395591659908),(-14720996813034873395416572593)⟩⟩,⟨⟨4698569893355039727456895936,4698569893355039727675567876⟩,⟨(-13563602963674017036776548538),(-13563602963674017036615154012)⟩⟩,⟨⟨4287805485929443700342645256,4287805485929443700542040610⟩,⟨(-12377828257670592144088338098),(-12377828257670592143941513841)⟩⟩,⟨⟨3886397599776523265338319014,3886397599776523265518587393⟩,⟨(-11219063502044455816169433770),(-11219063502044455816037683548)⟩⟩,⟨⟨3473340580412691300444932216,3473340580412691300606286626⟩,⟨(-10026670595442591581713583048),(-10026670595442591581595127046)⟩⟩,⟨⟨3072133445990435320165445331,3072133445990435320307900926⟩,⟨(-8868485360145152284717966999),(-8868485360145152284613946464)⟩⟩,⟨⟨2656435792071101113264950449,2656435792071101113387946312⟩,⟨(-7668469598186034814264267358),(-7668469598186034814174852464)⟩⟩,⟨⟨2256524817754308917888612059,2256524817754308917992772564⟩,⟨(-6514026054817607366941342927),(-6514026054817607366866309934)⟩⟩,⟨⟨1837153108049314193251390063,1837153108049314193335989206⟩,⟨(-5303404207374145887011630210),(-5303404207374145886951128831)⟩⟩,⟨⟨1440842106367455813482969064,1440842106367455813548914130⟩,⟨(-4159352889854990063696727991),(-4159352889854990063650445197)⟩⟩,⟨⟨1014414495963543606899319452,1014414495963543606945491836⟩,⟨(-2928362411572052199892260607),(-2928362411572052199860413868)⟩⟩,⟨⟨629264447029517718456932497,629264447029517718484715427⟩,⟨(-1816529989419765287734937456),(-1816529989419765287717661492)⟩⟩,⟨⟨178776584874023315345043551,178776584874023315352420050⟩,⟨(-516083547009096694060614982),(-516083547009096694057198524)⟩⟩]
noncomputable def column0_1_r2 : Fin 16 → Fin 16 → CBox := ![column0_1_r2_0,column0_1_r2_1,column0_1_r2_2,column0_1_r2_3,column0_1_r2_4,column0_1_r2_5,column0_1_r2_6,column0_1_r2_7,column0_1_r2_8,column0_1_r2_9,column0_1_r2_10,column0_1_r2_11,column0_1_r2_12,column0_1_r2_13,column0_1_r2_14,column0_1_r2_15]
noncomputable def column0_1_r3_0 : Fin 16 → CBox := ![⟨⟨178776584874023315345043551,178776584874023315352420050⟩,⟨(-103216709401819338812122997),(-103216709401819338811439704)⟩⟩,⟨⟨629264447029517718456932497,629264447029517718484715427⟩,⟨(-363305997883953057546987492),(-363305997883953057543532298)⟩⟩,⟨⟨1014414495963543606899319452,1014414495963543606945491836⟩,⟨(-585672482314410439978452122),(-585672482314410439972082773)⟩⟩,⟨⟨1440842106367455813482969064,1440842106367455813548914130⟩,⟨(-831870577970998012739345599),(-831870577970998012730089039)⟩⟩,⟨⟨1837153108049314193251390063,1837153108049314193335989206⟩,⟨(-1060680841474829177402326042),(-1060680841474829177390225766)⟩⟩,⟨⟨2256524817754308917888612059,2256524817754308917992772564⟩,⟨(-1302805210963521473388268586),(-1302805210963521473373261986)⟩⟩,⟨⟨2656435792071101113264950449,2656435792071101113387946312⟩,⟨(-1533693919637206962852853472),(-1533693919637206962834970492)⟩⟩,⟨⟨3072133445990435320165445331,3072133445990435320307900926⟩,⟨(-1773697072029030456943593400),(-1773697072029030456922789292)⟩⟩,⟨⟨3473340580412691300444932216,3473340580412691300606286626⟩,⟨(-2005334119088518316342716610),(-2005334119088518316319025409)⟩⟩,⟨⟨3886397599776523265338319014,3886397599776523265518587393⟩,⟨(-2243812700408891163233886754),(-2243812700408891163207536709)⟩⟩,⟨⟨4287805485929443700342645256,4287805485929443700542040610⟩,⟨(-2475565651534118428817667620),(-2475565651534118428788302768)⟩⟩,⟨⟨4698569893355039727456895936,4698569893355039727675567876⟩,⟨(-2712720592734803407355309708),(-2712720592734803407323030802)⟩⟩,⟨⟨5099502883647184281659101791,5099502883647184281896405779⟩,⟨(-2944199362606974679118331982),(-2944199362606974679083314518)⟩⟩,⟨⟨5508052685234101317787702162,5508052685234101318043671018⟩,⟨(-3180075700530549425280185216),(-3180075700530549425242562582)⟩⟩,⟨⟨5908018787060499827685692153,5908018787060499827960800832⟩,⟨(-3410996237086745874114274028),(-3410996237086745874073600333)⟩⟩,⟨⟨6314304889329281698004535867,6314304889329281698298941529⟩,⟨(-3645565627599630910004073950),(-3645565627599630909960384859)⟩⟩]
noncomputable def column0_1_r3_1 : Fin 16 → CBox := ![⟨⟨6712905375084154821591517905,6712905375084154821904686281⟩,⟨(-3875697725349322497819381515),(-3875697725349322497772831776)⟩⟩,⟨⟨7116811458893626802063770103,7116811458893626802395563162⟩,⟨(-4108893011564048690431636605),(-4108893011564048690382412022)⟩⟩,⟨⟨7513700288185479521540467670,7513700288185479521890412036⟩,⟨(-4338036883994055285215671033),(-4338036883994055285163904565)⟩⟩,⟨⟨7915071511567247979426046382,7915071511567247979796124405⟩,⟨(-4569768667858488719164634055),(-4569768667858488719109270839)⟩⟩,⟨⟨8309934963699564221982508264,8309934963699564222370158167⟩,⟨(-4797743188240226409390849092),(-4797743188240226409333238015)⟩⟩,⟨⟨8708593155276932932427908090,8708593155276932932833311204⟩,⟨(-5027908602462069633040300924),(-5027908602462069632980413190)⟩⟩,⟨⟨9101138730168082673484575348,9101138730168082673909876867⟩,⟨(-5254544895794671336509294448),(-5254544895794671336445769276)⟩⟩,⟨⟨9496891073954188850677231605,9496891073954188851119742689⟩,⟨(-5483032618012005057126405614),(-5483032618012005057060859541)⟩⟩,⟨⟨9886841054724459426517622953,9886841054724459426979481450⟩,⟨(-5708170344380210164521469685),(-5708170344380210164452552378)⟩⟩,⟨⟨10279485372927895294463645533,10279485372927895294945388796⟩,⟨(-5934863647190740938631074114),(-5934863647190740938558529218)⟩⟩,⟨⟨10666572908823690776476488447,10666572908823690776974473209⟩,⟨(-6158348740240127386071553083),(-6158348740240127385997372905)⟩⟩,⟨⟨11055901047314695423442775621,11055901047314695423960159589⟩,⟨(-6383127445801004818991044979),(-6383127445801004818913451226)⟩⟩,⟨⟨11439867680844907708743446504,11439867680844907709275832045⟩,⟨(-6604810685029507267970157380),(-6604810685029507267891581798)⟩⟩,⟨⟨11825667778884814561557998458,11825667778884814562110844115⟩,⟨(-6827552475486231500723730499),(-6827552475486231500641058265)⟩⟩,⟨⟨12206261841045965249591186361,12206261841045965250162373993⟩,⟨(-7047288559726945011820637143),(-7047288559726945011734987046)⟩⟩,⟨⟨12588319915260722390540711843,12588319915260722391131049653⟩,⟨(-7267869891720905065334293585),(-7267869891720905065245228290)⟩⟩]
noncomputable def column0_1_r3_2 : Fin 16 → CBox := ![⟨⟨12965295463818583363449180068,12965295463818583364053460907⟩,⟨(-7485516826158692936708098921),(-7485516826158692936618523124)⟩⟩,⟨⟨13343396554569321850761949332,13343396554569321851385864897⟩,⟨(-7703813592684522922709364427),(-7703813592684522922616014538)⟩⟩,⟨⟨13716512663740494235405315775,13716512663740494236047798743⟩,⟨(-7919232278753485093487517224),(-7919232278753485093390909763)⟩⟩,⟨⟨14090441693045962457595386696,14090441693045962458257003962⟩,⟨(-8135120304480812632801109356),(-8135120304480812632700933283)⟩⟩,⟨⟨14459461977215688467364746980,14459461977215688468046189311⟩,⟨(-8348174264882636139710255458),(-8348174264882636139606013785)⟩⟩,⟨⟨14829004411061715033476591211,14829004411061715034169368210⟩,⟨(-8561529688540629048775233422),(-8561529688540629048671838523)⟩⟩,⟨⟨15193696708276728727733043580,15193696708276728728444209873⟩,⟨(-8772084884509100211669534343),(-8772084884509100211562816226)⟩⟩,⟨⟨15558639082871133557380713137,15558639082871133558109122756⟩,⟨(-8982784462719881082751759077),(-8982784462719881082642384369)⟩⟩,⟨⟨15918775249752562214212026728,15918775249752562214958638540⟩,⟨(-9190709175613793904856513087),(-9190709175613793904743832061)⟩⟩,⟨⟨16278905600962081266704429937,16278905600962081267469497918⟩,⟨(-9398630530827964198351428325),(-9398630530827964198235294231)⟩⟩,⟨⟨16634261386743642866780375761,16634261386743642867563636162⟩,⟨(-9603795289407039775953571342),(-9603795289407039775834040966)⟩⟩,⟨⟨16989369609173106073628229986,16989369609173106074419944517⟩,⟨(-9808817117218139860115482073),(-9808817117218139859998172867)⟩⟩,⟨⟨17339724586802453970626691195,17339724586802453971437994950⟩,⟨(-10011094657864369181232186823),(-10011094657864369181110574873)⟩⟩,⟨⟨17689602740734276710807622757,17689602740734276711636928777⟩,⟨(-10213096904220476360366933303),(-10213096904220476360241925304)⟩⟩,⟨⟨18034740279655822663321397188,18034740279655822664169801425⟩,⟨(-10412362155224275855632707639),(-10412362155224275855503576030)⟩⟩,⟨⟨18379182858626920876327483180,18379182858626920877191511090⟩,⟨(-10611226170913608339509370747),(-10611226170913608339378107657)⟩⟩]
noncomputable def column0_1_r3_3 : Fin 16 → CBox := ![⟨⟨18718890128322294124742091272,18718890128322294125623709421⟩,⟨(-10807356254517904883268718785),(-10807356254517904883134094111)⟩⟩,⟨⟨19057694296448717007814968731,19057694296448717008714521551⟩,⟨(-11002964932188262360225137398),(-11002964932188262360086934221)⟩⟩,⟨⟨19391762292844942225631674328,19391762292844942226549272491⟩,⟨(-11195839179835261919537663172),(-11195839179835261919395722871)⟩⟩,⟨⟨19724728098486747676704624787,19724728098486747677623614457⟩,⟨(-11388077077353498909807719763),(-11388077077353498909671635391)⟩⟩,⟨⟨20052951687444352543693019028,20052951687444352544630996635⟩,⟨(-11577577054792557158352601889),(-11577577054792557158212119298)⟩⟩,⟨⟨20379882258044908823671827500,20379882258044908824627232256⟩,⟨(-11766330507735106277546062973),(-11766330507735106277402057425)⟩⟩,⟨⟨20702060231618653077514135938,20702060231618653078486607311⟩,⟨(-11952340047504875658392411012),(-11952340047504875658244995607)⟩⟩,⟨⟨21022761953305465944830905673,21022761953305465945819615946⟩,⟨(-12137497272850333510250567005),(-12137497272850333510100190101)⟩⟩,⟨⟨21338697095528772242817854704,21338697095528772243823597652⟩,⟨(-12319902512259422102348532831),(-12319902512259422102194640811)⟩⟩,⟨⟨21652979780165887256203981659,21652979780165887257222580939⟩,⟨(-12501353704836298717061264729),(-12501353704836298716906235756)⟩⟩,⟨⟨21962478939877190903319791707,21962478939877190904354998591⟩,⟨(-12680043128009582854845683789),(-12680043128009582854687256394)⟩⟩,⟨⟨22270155981605558912172408893,22270155981605558913222432091⟩,⟨(-12857680550874923843952607289),(-12857680550874923843791779232)⟩⟩,⟨⟨22573030150397963506324746398,22573030150397963507390135721⟩,⟨(-13032545033757802787356212949),(-13032545033757802787192570740)⟩⟩,⟨⟨22873918673218157793632791378,22873918673218157794713252775⟩,⟨(-13206263103404110813943020664),(-13206263103404110813776694358)⟩⟩,⟨⟨23169983067012150233402992277,23169983067012150234498695703⟩,⟨(-13377195960858535716651023281),(-13377195960858535716481818274)⟩⟩,⟨⟨23463904064604503189400126034,23463904064604503190510717994⟩,⟨(-13546891327938964042018061724),(-13546891327938964041846139238)⟩⟩]
noncomputable def column0_1_r3_4 : Fin 16 → CBox := ![⟨⟨23752978207657740000471741625,23752978207657740001571770629⟩,⟨(-13713788362246510701578022901),(-13713788362246510701417980423)⟩⟩,⟨⟨24039756676364397076336654404,24039756676364397077455386215⟩,⟨(-13879359988352087832800332724),(-13879359988352087832635227745)⟩⟩,⟨⟨24321664486771101359521816428,24321664486771101360658062134⟩,⟨(-14042119538577056534177262272),(-14042119538577056534007683798)⟩⟩,⟨⟨24601129552458858920050863715,24601129552458858921203476209⟩,⟨(-14203468769480979808496548849),(-14203468769480979808323110305)⟩⟩,⟨⟨24875699428374202213013872461,24875699428374202214182340300⟩,⟨(-14361991761252065402553891514),(-14361991761252065402376790280)⟩⟩,⟨⟨25147684467739387131865356375,25147684467739387133050387176⟩,⟨(-14519022396945105875718824300),(-14519022396945105875537600137)⟩⟩,⟨⟨25414749373705691726594826088,25414749373705691727793705878⟩,⟨(-14673212392295853925394341797),(-14673212392295853925210463214)⟩⟩,⟨⟨25679092130460598064985427706,25679092130460598066199712296⟩,⟨(-14825830754066626864282091260),(-14825830754066626864094605567)⟩⟩,⟨⟨25938489683322627373607501724,25938489683322627374837475606⟩,⟨(-14975594001038649664780437793),(-14975594001038649664589081834)⟩⟩,⟨⟨26195032379608320405503624877,26195032379608320406741567123⟩,⟨(-15123708995797826942511319715),(-15123708995797826942320494073)⟩⟩,⟨⟨26446604933591878656343996663,26446604933591878657597704169⟩,⟨(-15268954477560955958096201386),(-15268954477560955957901305118)⟩⟩,⟨⟨26695194376888032118987289206,26695194376888032120255173898⟩,⟨(-15412477659565689369658012281),(-15412477659565689369459902600)⟩⟩,⟨⟨26938789107485135128082117965,26938789107485135129364796501⟩,⟨(-15553117142849101159605394835),(-15553117142849101159403615819)⟩⟩,⟨⟨27179276793229187798304576163,27179276793229187799598970971⟩,⟨(-15691962772950220095176906082),(-15691962772950220094973172426)⟩⟩,⟨⟨27414745779588332834162075470,27414745779588332835471016601⟩,⟨(-15827910855610480798801638354),(-15827910855610480798594215754)⟩⟩,⟨⟨27646987989670052251449785177,27646987989670052252771286418⟩,⟨(-15961995958118355122997992660),(-15961995958118355122787963322)⟩⟩]
noncomputable def column0_1_r3_5 : Fin 16 → CBox := ![⟨⟨27874188295234711901800549946,27874188295234711903135250219⟩,⟨(-16093170115696076600666018504),(-16093170115696076600452912708)⟩⟩,⟨⟨28098046192495536939936313775,28098046192495536941283930505⟩,⟨(-16222414532939837524510159628),(-16222414532939837524294073670)⟩⟩,⟨⟨28316839943670277253154866425,28316839943670277254515976760⟩,⟨(-16348735164077581842693786215),(-16348735164077581842474285595)⟩⟩,⟨⟨28532179662507527615990998494,28532179662507527617365135880⟩,⟨(-16473061608715486665716457888),(-16473061608715486665493742891)⟩⟩,⟨⟨28742434125160893641861480127,28742434125160893643248730269⟩,⟨(-16594452079326727657735635357),(-16594452079326727657509554796)⟩⟩,⟨⟨28949126858313515181393223547,28949126858313515182742907096⟩,⟨(-16713786184451933189158100945),(-16713786184451933188957843321)⟩⟩,⟨⟨29150714511951410420311156694,29150714511951410421676338440⟩,⟨(-16830172870545077046884640704),(-16830172870545077046679466946)⟩⟩,⟨⟨29348636593525162299239089057,29348636593525162300618229709⟩,⟨(-16944443237620253763560514177),(-16944443237620253763351239682)⟩⟩,⟨⟨29541435202988933493559343004,29541435202988933494951363608⟩,⟨(-17055755566693547592076976629),(-17055755566693547591864121862)⟩⟩,⟨⟨29730468187763879466780408659,29730468187763879468184932941⟩,⟨(-17164893811339081078437188857),(-17164893811339081078220895748)⟩⟩,⟨⟨29914360872324529842068360900,29914360872324529843483925373⟩,⟨(-17271064302272175510326470701),(-17271064302272175510107481388)⟩⟩,⟨⟨30094391611375639619885179925,30094391611375639621311306202⟩,⟨(-17375005097925741011829399463),(-17375005097925741011607912904)⟩⟩,⟨⟨30269266911110177883470346877,30269266911110177884908523456⟩,⟨(-17475969399302093169312076503),(-17475969399302093169087130205)⟩⟩,⟨⟨30440187623762200860594791290,30440187623762200862042227763⟩,⟨(-17574650518761821309359635231),(-17574650518761821309132761145)⟩⟩,⟨⟨30605939563110598317290482364,30605939563110598318748522178⟩,⟨(-17670347445563321103923945483),(-17670347445563321103694264594)⟩⟩,⟨⟨30767647905240686647671097201,30767647905240686649139982855⟩,⟨(-17763709800422335702471386439),(-17763709800422335702238677869)⟩⟩]
noncomputable def column0_1_r3_6 : Fin 16 → CBox := ![⟨⟨30924176053652663074350147956,30924176053652663075824284034⟩,⟨(-17854081369043743985047350514),(-17854081369043743984814741173)⟩⟩,⟨⟨31076575182348133091041024294,31076575182348133092526624436⟩,⟨(-17942069047020338019559634177),(-17942069047020338019323454039)⟩⟩,⟨⟨31223784711938343739131124929,31223784711938343740624622092⟩,⟨(-18027060508556524316595655913),(-18027060508556524316357860618)⟩⟩,⟨⟨31366783346512185481295987957,31366783346512185482800400835⟩,⟨(-18109620808721480772207547841),(-18109620808721480771966310328)⟩⟩,⟨⟨31504585086650592892836119363,31504585086650592894349376320⟩,⟨(-18189180680485189148819883787),(-18189180680485189148576296176)⟩⟩,⟨⟨31638097566013635098402790916,31638097566013635099925627148⟩,⟨(-18266264146385615920836965556),(-18266264146385615920590517598)⟩⟩,⟨⟨31766408054785126235642793834,31766408054785126237157751296⟩,⟨(-18340344241617688782975492580),(-18340344241617688782736159642)⟩⟩,⟨⟨31890354391170951216414018816,31890354391170951217939618993⟩,⟨(-18411904692295112742210748944),(-18411904692295112741967750358)⟩⟩,⟨⟨32009095923644769041000989513,32009095923644769042535293779⟩,⟨(-18480460148032860152571103729),(-18480460148032860152325454666)⟩⟩,⟨⟨32123401852681396181920174651,32123401852681396183461992158⟩,⟨(-18546454706932127092418092518),(-18546454706932127092170391802)⟩⟩,⟨⟨32232502525936830261606082283,32232502525936830263156206759⟩,⟨(-18609444010004921362614655410),(-18609444010004921362364340676)⟩⟩,⟨⟨32337099553057724189831997179,32337099553057724191388212665⟩,⟨(-18669833131769604058831919389),(-18669833131769604058580179950)⟩⟩,⟨⟨32436493307917857221137799118,32436493307917857222700876515⟩,⟨(-18727218142893869538587780390),(-18727218142893869538334067101)⟩⟩,⟨⟨32531318751103864919533728983,32531318751103864921104603339⟩,⟨(-18781965638043336647455279534),(-18781965638043336647198961176)⟩⟩,⟨⟨32620945410534091403613052060,32620945410534091405183152505⟩,⟨(-18833711613991944818582839360),(-18833711613991944818328760353)⟩⟩,⟨⟨32705942439377387421274131431,32705942439377387422850695987⟩,⟨(-18882784671474940159804318197),(-18882784671474940159548207075)⟩⟩]
noncomputable def column0_1_r3_7 : Fin 16 → CBox := ![⟨⟨32785747743509981347056479572,32785747743509981348638333535⟩,⟨(-18928860285298653216332739041),(-18928860285298653216075170184)⟩⟩,⟨⟨32860865414590931772461155351,32860865414590931774049081709⟩,⟨(-18972229492918137711025355818),(-18972229492918137710765783416)⟩⟩,⟨⟨32930801052341203472860147815,32930801052341203474449387627⟩,⟨(-19012606852199205230848631118),(-19012606852199205230589699104)⟩⟩,⟨⟨32995994340909188938019572197,32995994340909188939613537402⟩,⟨(-19050246214903288591134105485),(-19050246214903288590873749132)⟩⟩,⟨⟨33056017978152788407431241770,33056017978152788409026940293⟩,⟨(-19084900878023621191428476952),(-19084900878023621191168320340)⟩⟩,⟨⟨33111247806102404777527897221,33111247806102404779128147404⟩,⟨(-19116787834057628919501267881),(-19116787834057628919239587963)⟩⟩,⟨⟨33161323110387142479252762765,33161323110387142480855145395⟩,⟨(-19145698824466174652045270199),(-19145698824466174651783360617)⟩⟩,⟨⟨33206556370521783190695519961,33206556370521783192299852709⟩,⟨(-19171814259381233834550004955),(-19171814259381233834287874139)⟩⟩,⟨⟨33246653032290985851650385882,33246653032290985853256597457⟩,⟨(-19194964077847288366910712048),(-19194964077847288366648298423)⟩⟩,⟨⟨33281862608866566223890120511,33281862608866566225498416821⟩,⟨(-19215292336361252436531452369),(-19215292336361252436268539313)⟩⟩,⟨⟨33311956359174495039300472962,33311956359174495040909534882⟩,⟨(-19232666971202460521350674606),(-19232666971202460521087921400)⟩⟩,⟨⟨33337121144716975240297671144,33337121144716975241907562915⟩,⟨(-19247195866909510668020988674),(-19247195866909510667758259649)⟩⟩,⟨⟨33357193769420233715579419031,33357193769420233717188908336⟩,⟨(-19258784802185279280706046105),(-19258784802185279280443950896)⟩⟩,⟨⟨33372298677811606172491527150,33372298677811606174100078101⟩,⟨(-19267505625111122805784291630),(-19267505625111122805523040278)⟩⟩,⟨⟨33382338028223777526412142514,33382338028223777528018675150⟩,⟨(-19273301846774078917340262132),(-19273301846774078917080376842)⟩⟩,⟨⟨33387374004052282215607154463,33387374004052282217210280500⟩,⟨(-19276209368774298548279272022),(-19276209368774298548021454253)⟩⟩]
noncomputable def column0_1_r3_8 : Fin 16 → CBox := ![⟨⟨33387374004052282215607154463,33387374004052282217210280500⟩,⟨(-19276209368774298548279272022),(-19276209368774298548021454253)⟩⟩,⟨⟨33382338028223777526412142514,33382338028223777528018675150⟩,⟨(-19273301846774078917340262132),(-19273301846774078917080376842)⟩⟩,⟨⟨33372298677811606172491527150,33372298677811606174100078101⟩,⟨(-19267505625111122805784291630),(-19267505625111122805523040278)⟩⟩,⟨⟨33357193769420233715579419031,33357193769420233717188908336⟩,⟨(-19258784802185279280706046105),(-19258784802185279280443950896)⟩⟩,⟨⟨33337121144716975240297671144,33337121144716975241907562915⟩,⟨(-19247195866909510668020988674),(-19247195866909510667758259649)⟩⟩,⟨⟨33311956359174495039300472962,33311956359174495040909534882⟩,⟨(-19232666971202460521350674606),(-19232666971202460521087921400)⟩⟩,⟨⟨33281862608866566223890120511,33281862608866566225498416821⟩,⟨(-19215292336361252436531452369),(-19215292336361252436268539313)⟩⟩,⟨⟨33246653032290985851650385882,33246653032290985853256597457⟩,⟨(-19194964077847288366910712048),(-19194964077847288366648298423)⟩⟩,⟨⟨33206556370521783190695519961,33206556370521783192299852709⟩,⟨(-19171814259381233834550004955),(-19171814259381233834287874139)⟩⟩,⟨⟨33161323110387142479252762765,33161323110387142480855145395⟩,⟨(-19145698824466174652045270199),(-19145698824466174651783360617)⟩⟩,⟨⟨33111247806102404777527897221,33111247806102404779128147404⟩,⟨(-19116787834057628919501267881),(-19116787834057628919239587963)⟩⟩,⟨⟨33056017978152788407431241770,33056017978152788409026940293⟩,⟨(-19084900878023621191428476952),(-19084900878023621191168320340)⟩⟩,⟨⟨32995994340909188938019572197,32995994340909188939613537402⟩,⟨(-19050246214903288591134105485),(-19050246214903288590873749132)⟩⟩,⟨⟨32930801052341203472860147815,32930801052341203474449387627⟩,⟨(-19012606852199205230848631118),(-19012606852199205230589699104)⟩⟩,⟨⟨32860865414590931772461155351,32860865414590931774049081709⟩,⟨(-18972229492918137711025355818),(-18972229492918137710765783416)⟩⟩,⟨⟨32785747743509981347056479572,32785747743509981348638333535⟩,⟨(-18928860285298653216332739041),(-18928860285298653216075170184)⟩⟩]
noncomputable def column0_1_r3_9 : Fin 16 → CBox := ![⟨⟨32705942439377387421274131431,32705942439377387422850695987⟩,⟨(-18882784671474940159804318197),(-18882784671474940159548207075)⟩⟩,⟨⟨32620945410534091403613052060,32620945410534091405183152505⟩,⟨(-18833711613991944818582839360),(-18833711613991944818328760353)⟩⟩,⟨⟨32531318751103864919533728983,32531318751103864921104603339⟩,⟨(-18781965638043336647455279534),(-18781965638043336647198961176)⟩⟩,⟨⟨32436493307917857221137799118,32436493307917857222700876515⟩,⟨(-18727218142893869538587780390),(-18727218142893869538334067101)⟩⟩,⟨⟨32337099553057724189831997179,32337099553057724191388212665⟩,⟨(-18669833131769604058831919389),(-18669833131769604058580179950)⟩⟩,⟨⟨32232502525936830261606082283,32232502525936830263156206759⟩,⟨(-18609444010004921362614655410),(-18609444010004921362364340676)⟩⟩,⟨⟨32123401852681396181920174651,32123401852681396183461992158⟩,⟨(-18546454706932127092418092518),(-18546454706932127092170391802)⟩⟩,⟨⟨32009095923644769041000989513,32009095923644769042535293779⟩,⟨(-18480460148032860152571103729),(-18480460148032860152325454666)⟩⟩,⟨⟨31890354391170951216414018816,31890354391170951217939618993⟩,⟨(-18411904692295112742210748944),(-18411904692295112741967750358)⟩⟩,⟨⟨31766408054785126235642793834,31766408054785126237157751296⟩,⟨(-18340344241617688782975492580),(-18340344241617688782736159642)⟩⟩,⟨⟨31638097566013635098402790916,31638097566013635099925627148⟩,⟨(-18266264146385615920836965556),(-18266264146385615920590517598)⟩⟩,⟨⟨31504585086650592892836119363,31504585086650592894349376320⟩,⟨(-18189180680485189148819883787),(-18189180680485189148576296176)⟩⟩,⟨⟨31366783346512185481295987957,31366783346512185482800400835⟩,⟨(-18109620808721480772207547841),(-18109620808721480771966310328)⟩⟩,⟨⟨31223784711938343739131124929,31223784711938343740624622092⟩,⟨(-18027060508556524316595655913),(-18027060508556524316357860618)⟩⟩,⟨⟨31076575182348133091041024294,31076575182348133092526624436⟩,⟨(-17942069047020338019559634177),(-17942069047020338019323454039)⟩⟩,⟨⟨30924176053652663074350147956,30924176053652663075824284034⟩,⟨(-17854081369043743985047350514),(-17854081369043743984814741173)⟩⟩]
noncomputable def column0_1_r3_10 : Fin 16 → CBox := ![⟨⟨30767647905240686647671097201,30767647905240686649139982855⟩,⟨(-17763709800422335702471386439),(-17763709800422335702238677869)⟩⟩,⟨⟨30605939563110598317290482364,30605939563110598318748522178⟩,⟨(-17670347445563321103923945483),(-17670347445563321103694264594)⟩⟩,⟨⟨30440187623762200860594791290,30440187623762200862042227763⟩,⟨(-17574650518761821309359635231),(-17574650518761821309132761145)⟩⟩,⟨⟨30269266911110177883470346877,30269266911110177884908523456⟩,⟨(-17475969399302093169312076503),(-17475969399302093169087130205)⟩⟩,⟨⟨30094391611375639619885179925,30094391611375639621311306202⟩,⟨(-17375005097925741011829399463),(-17375005097925741011607912904)⟩⟩,⟨⟨29914360872324529842068360900,29914360872324529843483925373⟩,⟨(-17271064302272175510326470701),(-17271064302272175510107481388)⟩⟩,⟨⟨29730468187763879466780408659,29730468187763879468184932941⟩,⟨(-17164893811339081078437188857),(-17164893811339081078220895748)⟩⟩,⟨⟨29541435202988933493559343004,29541435202988933494951363608⟩,⟨(-17055755566693547592076976629),(-17055755566693547591864121862)⟩⟩,⟨⟨29348636593525162299239089057,29348636593525162300618229709⟩,⟨(-16944443237620253763560514177),(-16944443237620253763351239682)⟩⟩,⟨⟨29150714511951410420311156694,29150714511951410421676338440⟩,⟨(-16830172870545077046884640704),(-16830172870545077046679466946)⟩⟩,⟨⟨28949126858313515181393223547,28949126858313515182742907096⟩,⟨(-16713786184451933189158100945),(-16713786184451933188957843321)⟩⟩,⟨⟨28742434125160893641861480127,28742434125160893643248730269⟩,⟨(-16594452079326727657735635357),(-16594452079326727657509554796)⟩⟩,⟨⟨28532179662507527615990998494,28532179662507527617365135880⟩,⟨(-16473061608715486665716457888),(-16473061608715486665493742891)⟩⟩,⟨⟨28316839943670277253154866425,28316839943670277254515976760⟩,⟨(-16348735164077581842693786215),(-16348735164077581842474285595)⟩⟩,⟨⟨28098046192495536939936313775,28098046192495536941283930505⟩,⟨(-16222414532939837524510159628),(-16222414532939837524294073670)⟩⟩,⟨⟨27874188295234711901800549946,27874188295234711903135250219⟩,⟨(-16093170115696076600666018504),(-16093170115696076600452912708)⟩⟩]
noncomputable def column0_1_r3_11 : Fin 16 → CBox := ![⟨⟨27646987989670052251449785177,27646987989670052252771286418⟩,⟨(-15961995958118355122997992660),(-15961995958118355122787963322)⟩⟩,⟨⟨27414745779588332834162075470,27414745779588332835471016601⟩,⟨(-15827910855610480798801638354),(-15827910855610480798594215754)⟩⟩,⟨⟨27179276793229187798304576163,27179276793229187799598970971⟩,⟨(-15691962772950220095176906082),(-15691962772950220094973172426)⟩⟩,⟨⟨26938789107485135128082117965,26938789107485135129364796501⟩,⟨(-15553117142849101159605394835),(-15553117142849101159403615819)⟩⟩,⟨⟨26695194376888032118987289206,26695194376888032120255173898⟩,⟨(-15412477659565689369658012281),(-15412477659565689369459902600)⟩⟩,⟨⟨26446604933591878656343996663,26446604933591878657597704169⟩,⟨(-15268954477560955958096201386),(-15268954477560955957901305118)⟩⟩,⟨⟨26195032379608320405503624877,26195032379608320406741567123⟩,⟨(-15123708995797826942511319715),(-15123708995797826942320494073)⟩⟩,⟨⟨25938489683322627373607501724,25938489683322627374837475606⟩,⟨(-14975594001038649664780437793),(-14975594001038649664589081834)⟩⟩,⟨⟨25679092130460598064985427706,25679092130460598066199712296⟩,⟨(-14825830754066626864282091260),(-14825830754066626864094605567)⟩⟩,⟨⟨25414749373705691726594826088,25414749373705691727793705878⟩,⟨(-14673212392295853925394341797),(-14673212392295853925210463214)⟩⟩,⟨⟨25147684467739387131865356375,25147684467739387133050387176⟩,⟨(-14519022396945105875718824300),(-14519022396945105875537600137)⟩⟩,⟨⟨24875699428374202213013872461,24875699428374202214182340300⟩,⟨(-14361991761252065402553891514),(-14361991761252065402376790280)⟩⟩,⟨⟨24601129552458858920050863715,24601129552458858921203476209⟩,⟨(-14203468769480979808496548849),(-14203468769480979808323110305)⟩⟩,⟨⟨24321664486771101359521816428,24321664486771101360658062134⟩,⟨(-14042119538577056534177262272),(-14042119538577056534007683798)⟩⟩,⟨⟨24039756676364397076336654404,24039756676364397077455386215⟩,⟨(-13879359988352087832800332724),(-13879359988352087832635227745)⟩⟩,⟨⟨23752978207657740000471741625,23752978207657740001571770629⟩,⟨(-13713788362246510701578022901),(-13713788362246510701417980423)⟩⟩]
noncomputable def column0_1_r3_12 : Fin 16 → CBox := ![⟨⟨23463904064604503189400126034,23463904064604503190510717994⟩,⟨(-13546891327938964042018061724),(-13546891327938964041846139238)⟩⟩,⟨⟨23169983067012150233402992277,23169983067012150234498695703⟩,⟨(-13377195960858535716651023281),(-13377195960858535716481818274)⟩⟩,⟨⟨22873918673218157793632791378,22873918673218157794713252775⟩,⟨(-13206263103404110813943020664),(-13206263103404110813776694358)⟩⟩,⟨⟨22573030150397963506324746398,22573030150397963507390135721⟩,⟨(-13032545033757802787356212949),(-13032545033757802787192570740)⟩⟩,⟨⟨22270155981605558912172408893,22270155981605558913222432091⟩,⟨(-12857680550874923843952607289),(-12857680550874923843791779232)⟩⟩,⟨⟨21962478939877190903319791707,21962478939877190904354998591⟩,⟨(-12680043128009582854845683789),(-12680043128009582854687256394)⟩⟩,⟨⟨21652979780165887256203981659,21652979780165887257222580939⟩,⟨(-12501353704836298717061264729),(-12501353704836298716906235756)⟩⟩,⟨⟨21338697095528772242817854704,21338697095528772243823597652⟩,⟨(-12319902512259422102348532831),(-12319902512259422102194640811)⟩⟩,⟨⟨21022761953305465944830905673,21022761953305465945819615946⟩,⟨(-12137497272850333510250567005),(-12137497272850333510100190101)⟩⟩,⟨⟨20702060231618653077514135938,20702060231618653078486607311⟩,⟨(-11952340047504875658392411012),(-11952340047504875658244995607)⟩⟩,⟨⟨20379882258044908823671827500,20379882258044908824627232256⟩,⟨(-11766330507735106277546062973),(-11766330507735106277402057425)⟩⟩,⟨⟨20052951687444352543693019028,20052951687444352544630996635⟩,⟨(-11577577054792557158352601889),(-11577577054792557158212119298)⟩⟩,⟨⟨19724728098486747676704624787,19724728098486747677623614457⟩,⟨(-11388077077353498909807719763),(-11388077077353498909671635391)⟩⟩,⟨⟨19391762292844942225631674328,19391762292844942226549272491⟩,⟨(-11195839179835261919537663172),(-11195839179835261919395722871)⟩⟩,⟨⟨19057694296448717007814968731,19057694296448717008714521551⟩,⟨(-11002964932188262360225137398),(-11002964932188262360086934221)⟩⟩,⟨⟨18718890128322294124742091272,18718890128322294125623709421⟩,⟨(-10807356254517904883268718785),(-10807356254517904883134094111)⟩⟩]
noncomputable def column0_1_r3_13 : Fin 16 → CBox := ![⟨⟨18379182858626920876327483180,18379182858626920877191511090⟩,⟨(-10611226170913608339509370747),(-10611226170913608339378107657)⟩⟩,⟨⟨18034740279655822663321397188,18034740279655822664169801425⟩,⟨(-10412362155224275855632707639),(-10412362155224275855503576030)⟩⟩,⟨⟨17689602740734276710807622757,17689602740734276711636928777⟩,⟨(-10213096904220476360366933303),(-10213096904220476360241925304)⟩⟩,⟨⟨17339724586802453970626691195,17339724586802453971437994950⟩,⟨(-10011094657864369181232186823),(-10011094657864369181110574873)⟩⟩,⟨⟨16989369609173106073628229986,16989369609173106074419944517⟩,⟨(-9808817117218139860115482073),(-9808817117218139859998172867)⟩⟩,⟨⟨16634261386743642866780375761,16634261386743642867563636162⟩,⟨(-9603795289407039775953571342),(-9603795289407039775834040966)⟩⟩,⟨⟨16278905600962081266704429937,16278905600962081267469497918⟩,⟨(-9398630530827964198351428325),(-9398630530827964198235294231)⟩⟩,⟨⟨15918775249752562214212026728,15918775249752562214958638540⟩,⟨(-9190709175613793904856513087),(-9190709175613793904743832061)⟩⟩,⟨⟨15558639082871133557380713137,15558639082871133558109122756⟩,⟨(-8982784462719881082751759077),(-8982784462719881082642384369)⟩⟩,⟨⟨15193696708276728727733043580,15193696708276728728444209873⟩,⟨(-8772084884509100211669534343),(-8772084884509100211562816226)⟩⟩,⟨⟨14829004411061715033476591211,14829004411061715034169368210⟩,⟨(-8561529688540629048775233422),(-8561529688540629048671838523)⟩⟩,⟨⟨14459461977215688467364746980,14459461977215688468046189311⟩,⟨(-8348174264882636139710255458),(-8348174264882636139606013785)⟩⟩,⟨⟨14090441693045962457595386696,14090441693045962458257003962⟩,⟨(-8135120304480812632801109356),(-8135120304480812632700933283)⟩⟩,⟨⟨13716512663740494235405315775,13716512663740494236047798743⟩,⟨(-7919232278753485093487517224),(-7919232278753485093390909763)⟩⟩,⟨⟨13343396554569321850761949332,13343396554569321851385864897⟩,⟨(-7703813592684522922709364427),(-7703813592684522922616014538)⟩⟩,⟨⟨12965295463818583363449180068,12965295463818583364053460907⟩,⟨(-7485516826158692936708098921),(-7485516826158692936618523124)⟩⟩]
noncomputable def column0_1_r3_14 : Fin 16 → CBox := ![⟨⟨12588319915260722390540711843,12588319915260722391131049653⟩,⟨(-7267869891720905065334293585),(-7267869891720905065245228290)⟩⟩,⟨⟨12206261841045965249591186361,12206261841045965250162373993⟩,⟨(-7047288559726945011820637143),(-7047288559726945011734987046)⟩⟩,⟨⟨11825667778884814561557998458,11825667778884814562110844115⟩,⟨(-6827552475486231500723730499),(-6827552475486231500641058265)⟩⟩,⟨⟨11439867680844907708743446504,11439867680844907709275832045⟩,⟨(-6604810685029507267970157380),(-6604810685029507267891581798)⟩⟩,⟨⟨11055901047314695423442775621,11055901047314695423960159589⟩,⟨(-6383127445801004818991044979),(-6383127445801004818913451226)⟩⟩,⟨⟨10666572908823690776476488447,10666572908823690776974473209⟩,⟨(-6158348740240127386071553083),(-6158348740240127385997372905)⟩⟩,⟨⟨10279485372927895294463645533,10279485372927895294945388796⟩,⟨(-5934863647190740938631074114),(-5934863647190740938558529218)⟩⟩,⟨⟨9886841054724459426517622953,9886841054724459426979481450⟩,⟨(-5708170344380210164521469685),(-5708170344380210164452552378)⟩⟩,⟨⟨9496891073954188850677231605,9496891073954188851119742689⟩,⟨(-5483032618012005057126405614),(-5483032618012005057060859541)⟩⟩,⟨⟨9101138730168082673484575348,9101138730168082673909876867⟩,⟨(-5254544895794671336509294448),(-5254544895794671336445769276)⟩⟩,⟨⟨8708593155276932932427908090,8708593155276932932833311204⟩,⟨(-5027908602462069633040300924),(-5027908602462069632980413190)⟩⟩,⟨⟨8309934963699564221982508264,8309934963699564222370158167⟩,⟨(-4797743188240226409390849092),(-4797743188240226409333238015)⟩⟩,⟨⟨7915071511567247979426046382,7915071511567247979796124405⟩,⟨(-4569768667858488719164634055),(-4569768667858488719109270839)⟩⟩,⟨⟨7513700288185479521540467670,7513700288185479521890412036⟩,⟨(-4338036883994055285215671033),(-4338036883994055285163904565)⟩⟩,⟨⟨7116811458893626802063770103,7116811458893626802395563162⟩,⟨(-4108893011564048690431636605),(-4108893011564048690382412022)⟩⟩,⟨⟨6712905375084154821591517905,6712905375084154821904686281⟩,⟨(-3875697725349322497819381515),(-3875697725349322497772831776)⟩⟩]
noncomputable def column0_1_r3_15 : Fin 16 → CBox := ![⟨⟨6314304889329281698004535867,6314304889329281698298941529⟩,⟨(-3645565627599630910004073950),(-3645565627599630909960384859)⟩⟩,⟨⟨5908018787060499827685692153,5908018787060499827960800832⟩,⟨(-3410996237086745874114274028),(-3410996237086745874073600333)⟩⟩,⟨⟨5508052685234101317787702162,5508052685234101318043671018⟩,⟨(-3180075700530549425280185216),(-3180075700530549425242562582)⟩⟩,⟨⟨5099502883647184281659101791,5099502883647184281896405779⟩,⟨(-2944199362606974679118331982),(-2944199362606974679083314518)⟩⟩,⟨⟨4698569893355039727456895936,4698569893355039727675567876⟩,⟨(-2712720592734803407355309708),(-2712720592734803407323030802)⟩⟩,⟨⟨4287805485929443700342645256,4287805485929443700542040610⟩,⟨(-2475565651534118428817667620),(-2475565651534118428788302768)⟩⟩,⟨⟨3886397599776523265338319014,3886397599776523265518587393⟩,⟨(-2243812700408891163233886754),(-2243812700408891163207536709)⟩⟩,⟨⟨3473340580412691300444932216,3473340580412691300606286626⟩,⟨(-2005334119088518316342716610),(-2005334119088518316319025409)⟩⟩,⟨⟨3072133445990435320165445331,3072133445990435320307900926⟩,⟨(-1773697072029030456943593400),(-1773697072029030456922789292)⟩⟩,⟨⟨2656435792071101113264950449,2656435792071101113387946312⟩,⟨(-1533693919637206962852853472),(-1533693919637206962834970492)⟩⟩,⟨⟨2256524817754308917888612059,2256524817754308917992772564⟩,⟨(-1302805210963521473388268586),(-1302805210963521473373261986)⟩⟩,⟨⟨1837153108049314193251390063,1837153108049314193335989206⟩,⟨(-1060680841474829177402326042),(-1060680841474829177390225766)⟩⟩,⟨⟨1440842106367455813482969064,1440842106367455813548914130⟩,⟨(-831870577970998012739345599),(-831870577970998012730089039)⟩⟩,⟨⟨1014414495963543606899319452,1014414495963543606945491836⟩,⟨(-585672482314410439978452122),(-585672482314410439972082773)⟩⟩,⟨⟨629264447029517718456932497,629264447029517718484715427⟩,⟨(-363305997883953057546987492),(-363305997883953057543532298)⟩⟩,⟨⟨178776584874023315345043551,178776584874023315352420050⟩,⟨(-103216709401819338812122997),(-103216709401819338811439704)⟩⟩]
noncomputable def column0_1_r3 : Fin 16 → Fin 16 → CBox := ![column0_1_r3_0,column0_1_r3_1,column0_1_r3_2,column0_1_r3_3,column0_1_r3_4,column0_1_r3_5,column0_1_r3_6,column0_1_r3_7,column0_1_r3_8,column0_1_r3_9,column0_1_r3_10,column0_1_r3_11,column0_1_r3_12,column0_1_r3_13,column0_1_r3_14,column0_1_r3_15]
noncomputable def column0_1_r4_0 : Fin 16 → CBox := ![⟨⟨357553169748046630694215770,357553169748046630700711430⟩,⟨0,0⟩⟩,⟨⟨1258528894059035436928397235,1258528894059035436954898614⟩,⟨0,0⟩⟩,⟨⟨2028828991927087213822065804,2028828991927087213867556772⟩,⟨0,0⟩⟩,⟨⟨2881684212734911626999212952,2881684212734911627064553436⟩,⟨0,0⟩⟩,⟨⟨3674306216098628386545207360,3674306216098628386629551179⟩,⟨0,0⟩⟩,⟨⟨4513049635508617835829336327,4513049635508617835933432919⟩,⟨0,0⟩⟩,⟨⟨5312871584142202226591248655,5312871584142202226714544867⟩,⟨0,0⟩⟩,⟨⟨6144266891980870640401838545,6144266891980870640544853969⟩,⟨0,0⟩⟩,⟨⟨6946681160825382600970077797,6946681160825382601132359888⟩,⟨0,0⟩⟩,⟨⟨7772795199553046530766390537,7772795199553046530947422277⟩,⟨0,0⟩⟩,⟨⟨8575610971858887400784313139,8575610971858887400985058594⟩,⟨0,0⟩⟩,⟨⟨9397139786710079455022300696,9397139786710079455242626929⟩,⟨0,0⟩⟩,⟨⟨10199005767294368563435971558,10199005767294368563675043583⟩,⟨0,0⟩⟩,⟨⟨11016105370468202635702607352,11016105370468202635960139008⟩,⟨0,0⟩⟩,⟨⟨11816037574120999655507824155,11816037574120999655785161813⟩,⟨0,0⟩⟩,⟨⟨12628609778658563396154894359,12628609778658563396452060432⟩,⟨0,0⟩⟩]
noncomputable def column0_1_r4_1 : Fin 16 → CBox := ![⟨⟨13425810750168309643338063720,13425810750168309643654344652⟩,⟨0,0⟩⟩,⟨⟨14233622917787253604291895928,14233622917787253604626770603⟩,⟨0,0⟩⟩,⟨⟨15027400576370959043254456816,15027400576370959043607302595⟩,⟨0,0⟩⟩,⟨⟨15830143023134495959034883511,15830143023134495959409458062⟩,⟨0,0⟩⟩,⟨⟨16619869927399128444156926255,16619869927399128444548406607⟩,⟨0,0⟩⟩,⟨⟨17417186310553865865056932525,17417186310553865865465506063⟩,⟨0,0⟩⟩,⟨⟨18202277460336165347179332492,18202277460336165347609571938⟩,⟨0,0⟩⟩,⟨⟨18993782147908377701573784515,18993782147908377702020164072⟩,⟨0,0⟩⟩,⟨⟨19773682109448918853263572721,19773682109448918853730636086⟩,⟨0,0⟩⟩,⟨⟨20558970745855790589164685613,20558970745855790589653383046⟩,⟨0,0⟩⟩,⟨⟨21333145817647381553199310844,21333145817647381553702612468⟩,⟨0,0⟩⟩,⟨⟨22111802094629390847140876340,22111802094629390847664994079⟩,⟨0,0⟩⟩,⟨⟨22879735361689815417751085435,22879735361689815418287471662⟩,⟨0,0⟩⟩,⟨⟨23651335557769629123389099016,23651335557769629123948586131⟩,⟨0,0⟩⟩,⟨⟨24412523682091930499464264266,24412523682091930500042856444⟩,⟨0,0⟩⟩,⟨⟨25176639830521444781372138483,25176639830521444781971384511⟩,⟨0,0⟩⟩]
noncomputable def column0_1_r4_2 : Fin 16 → CBox := ![⟨⟨25930590927637166727197780810,25930590927637166727807501141⟩,⟨0,0⟩⟩,⟨⟨26686793109138643701832051207,26686793109138643702463577249⟩,⟨0,0⟩⟩,⟨⟨27433025327480988471127400841,27433025327480988471778828195⟩,⟨0,0⟩⟩,⟨⟨28180883386091924915516178205,28180883386091924916188603112⟩,⟨0,0⟩⟩,⟨⟨28918923954431376935063420932,28918923954431376935758451650⟩,⟨0,0⟩⟩,⟨⟨29658008822123430067295643610,29658008822123430067996275232⟩,⟨0,0⟩⟩,⟨⟨30387393416553457455816970557,30387393416553457456537536350⟩,⟨0,0⟩⟩,⟨⟨31117278165742267115120737654,31117278165742267115858934133⟩,⟨0,0⟩⟩,⟨⟨31837550499505124428791681823,31837550499505124429549648713⟩,⟨0,0⟩⟩,⟨⟨32557811201924162533784805095,32557811201924162534563050614⟩,⟨0,0⟩⟩,⟨⟨33268522773487285733944903334,33268522773487285734743120511⟩,⟨0,0⟩⟩,⟨⟨33978739218346212147648812658,33978739218346212148447536349⟩,⟨0,0⟩⟩,⟨⟨34679449173604907941653826177,34679449173604907942475546112⟩,⟨0,0⟩⟩,⟨⟨35379205481468553422023769392,35379205481468553422865333677⟩,⟨0,0⟩⟩,⟨⟨36069480559311645327059288863,36069480559311645327923108363⟩,⟨0,0⟩⟩,⟨⟨36758365717253841753079415407,36758365717253841753958573133⟩,⟨0,0⟩⟩]
noncomputable def column0_1_r4_3 : Fin 16 → CBox := ![⟨⟨37437780256644588249916476794,37437780256644588250815124592⟩,⟨0,0⟩⟩,⟨⟨38115388592897434016070056060,38115388592897434016988924505⟩,⟨0,0⟩⟩,⟨⟨38783524585689884451711182224,38783524585689884452650711415⟩,⟨0,0⟩⟩,⟨⟨39449456196973495353864772658,39449456196973495354791705830⟩,⟨0,0⟩⟩,⟨⟨40105903374888705087849141139,40105903374888705088798890188⟩,⟨0,0⟩⟩,⟨⟨40759764516089817647814308222,40759764516089817648783811292⟩,⟨0,0⟩⟩,⟨⟨41404120463237306155506365479,41404120463237306156495121020⟩,⟨0,0⟩⟩,⟨⟨42045523906610931890147311237,42045523906610931891153732001⟩,⟨0,0⟩⟩,⟨⟨42677394191057544486128505509,42677394191057544487154399202⟩,⟨0,0⟩⟩,⟨⟨43305959560331774512908017467,43305959560331774513945107729⟩,⟨0,0⟩⟩,⟨⟨43924957879754381807146785139,43924957879754381808202795457⟩,⟨0,0⟩⟩,⟨⟨44540311963211117824859125008,44540311963211117825930556959⟩,⟨0,0⟩⟩,⟨⟨45146060300795927013170794598,45146060300795927014258969641⟩,⟨0,0⟩⟩,⟨⟨45747837346436315587793833280,45747837346436315588898255025⟩,⟨0,0⟩⟩,⟨⟨46339966134024300467341072392,46339966134024300468462303567⟩,⟨0,0⟩⟩,⟨⟨46927808129209006379342127723,46927808129209006380479560335⟩,⟨0,0⟩⟩]
noncomputable def column0_1_r4_10 : Fin 16 → CBox := ![⟨⟨61535295810481373296052742795,61535295810481373297569417317⟩,⟨0,0⟩⟩,⟨⟨61211879126221196635287778626,61211879126221196636790230459⟩,⟨0,0⟩⟩,⟨⟨60880375247524401721892568601,60880375247524401723381469504⟩,⟨0,0⟩⟩,⟨⟨60538533822220355767639732530,60538533822220355769118008136⟩,⟨0,0⟩⟩,⟨⟨60188783222751279240465360054,60188783222751279241927612199⟩,⟨0,0⟩⟩,⟨⟨59828721744649059684827564373,59828721744649059686277008174⟩,⟨0,0⟩⟩,⟨⟨59460936375527758934247413071,59460936375527758935683270129⟩,⟨0,0⟩⟩,⟨⟨59082870405977866987800916230,59082870405977866989220496994⟩,⟨0,0⟩⟩,⟨⟨58697273187050324599155955844,58697273187050324600558681688⟩,⟨0,0⟩⟩,⟨⟨58301429023902820841295520304,58301429023902820842679469964⟩,⟨0,0⟩⟩,⟨⟨57898253716627030363454998543,57898253716627030364817262744⟩,⟨0,0⟩⟩,⟨⟨57484868250321787284386738337,57484868250321787285833682453⟩,⟨0,0⟩⟩,⟨⟨57064359325015055232640919452,57064359325015055234071349294⟩,⟨0,0⟩⟩,⟨⟨56633679887340554506963682257,56633679887340554508378004113⟩,⟨0,0⟩⟩,⟨⟨56196092384991073880521524132,56196092384991073881918964427⟩,⟨0,0⟩⟩,⟨⟨55748376590469423804244826698,55748376590469423805626773633⟩,⟨0,0⟩⟩]
noncomputable def column0_1_r4_11 : Fin 16 → CBox := ![⟨⟨55293975979340104503538050193,55293975979340104504904092996⟩,⟨0,0⟩⟩,⟨⟨54829491559176665668957267376,54829491559176665670308916768⟩,⟨0,0⟩⟩,⟨⟨54358553586458375597236830837,54358553586458375598570263431⟩,⟨0,0⟩⟩,⟨⟨53877578214970270256786360616,53877578214970270258107468315⟩,⟨0,0⟩⟩,⟨⟨53390388753776064238591077519,53390388753776064239893848690⟩,⟨0,0⟩⟩,⟨⟨52893209867183757313298751506,52893209867183757314584650158⟩,⟨0,0⟩⟩,⟨⟨52390064759216640811612198114,52390064759216640812878185885⟩,⟨0,0⟩⟩,⟨⟨51876979366645254747814027209,51876979366645254749075927452⟩,⟨0,0⟩⟩,⟨⟨51358184260921196130563888643,51358184260921196131806391362⟩,⟨0,0⟩⟩,⟨⟨50829498747411383453776580671,50829498747411383455000483261⟩,⟨0,0⟩⟩,⟨⟨50295368935478774264311473647,50295368935478774265520013456⟩,⟨0,0⟩⟩,⟨⟨49751398856748404426602224593,49751398856748404427790200929⟩,⟨0,0⟩⟩,⟨⟨49202259104917717840669866180,49202259104917717841838813667⟩,⟨0,0⟩⟩,⟨⟨48643328973542202719605317639,48643328973542202720754439487⟩,⟨0,0⟩⟩,⟨⟨48079513352728794153228483208,48079513352728794154355598030⟩,⟨0,0⟩⟩,⟨⟨47505956415315480001492034784,47505956415315480002594989723⟩,⟨0,0⟩⟩]
noncomputable def column0_1_r4_12 : Fin 16 → CBox := ![⟨⟨46927808129209006379342127723,46927808129209006380479560335⟩,⟨0,0⟩⟩,⟨⟨46339966134024300467341072392,46339966134024300468462303567⟩,⟨0,0⟩⟩,⟨⟨45747837346436315587793833280,45747837346436315588898255025⟩,⟨0,0⟩⟩,⟨⟨45146060300795927013170794598,45146060300795927014258969641⟩,⟨0,0⟩⟩,⟨⟨44540311963211117824859125008,44540311963211117825930556959⟩,⟨0,0⟩⟩,⟨⟨43924957879754381807146785139,43924957879754381808202795457⟩,⟨0,0⟩⟩,⟨⟨43305959560331774512908017467,43305959560331774513945107729⟩,⟨0,0⟩⟩,⟨⟨42677394191057544486128505509,42677394191057544487154399202⟩,⟨0,0⟩⟩,⟨⟨42045523906610931890147311237,42045523906610931891153732001⟩,⟨0,0⟩⟩,⟨⟨41404120463237306155506365479,41404120463237306156495121020⟩,⟨0,0⟩⟩,⟨⟨40759764516089817647814308222,40759764516089817648783811292⟩,⟨0,0⟩⟩,⟨⟨40105903374888705087849141139,40105903374888705088798890188⟩,⟨0,0⟩⟩,⟨⟨39449456196973495353864772658,39449456196973495354791705830⟩,⟨0,0⟩⟩,⟨⟨38783524585689884451711182224,38783524585689884452650711415⟩,⟨0,0⟩⟩,⟨⟨38115388592897434016070056060,38115388592897434016988924505⟩,⟨0,0⟩⟩,⟨⟨37437780256644588249916476794,37437780256644588250815124592⟩,⟨0,0⟩⟩]
noncomputable def column0_1_r4_13 : Fin 16 → CBox := ![⟨⟨36758365717253841753079415407,36758365717253841753958573133⟩,⟨0,0⟩⟩,⟨⟨36069480559311645327059288863,36069480559311645327923108363⟩,⟨0,0⟩⟩,⟨⟨35379205481468553422023769392,35379205481468553422865333677⟩,⟨0,0⟩⟩,⟨⟨34679449173604907941653826177,34679449173604907942475546112⟩,⟨0,0⟩⟩,⟨⟨33978739218346212147648812658,33978739218346212148447536349⟩,⟨0,0⟩⟩,⟨⟨33268522773487285733944903334,33268522773487285734743120511⟩,⟨0,0⟩⟩,⟨⟨32557811201924162533784805095,32557811201924162534563050614⟩,⟨0,0⟩⟩,⟨⟨31837550499505124428791681823,31837550499505124429549648713⟩,⟨0,0⟩⟩,⟨⟨31117278165742267115120737654,31117278165742267115858934133⟩,⟨0,0⟩⟩,⟨⟨30387393416553457455816970557,30387393416553457456537536350⟩,⟨0,0⟩⟩,⟨⟨29658008822123430067295643610,29658008822123430067996275232⟩,⟨0,0⟩⟩,⟨⟨28918923954431376935063420932,28918923954431376935758451650⟩,⟨0,0⟩⟩,⟨⟨28180883386091924915516178205,28180883386091924916188603112⟩,⟨0,0⟩⟩,⟨⟨27433025327480988471127400841,27433025327480988471778828195⟩,⟨0,0⟩⟩,⟨⟨26686793109138643701832051207,26686793109138643702463577249⟩,⟨0,0⟩⟩,⟨⟨25930590927637166727197780810,25930590927637166727807501141⟩,⟨0,0⟩⟩]
noncomputable def column0_1_r4_14 : Fin 16 → CBox := ![⟨⟨25176639830521444781372138483,25176639830521444781971384511⟩,⟨0,0⟩⟩,⟨⟨24412523682091930499464264266,24412523682091930500042856444⟩,⟨0,0⟩⟩,⟨⟨23651335557769629123389099016,23651335557769629123948586131⟩,⟨0,0⟩⟩,⟨⟨22879735361689815417751085435,22879735361689815418287471662⟩,⟨0,0⟩⟩,⟨⟨22111802094629390847140876340,22111802094629390847664994079⟩,⟨0,0⟩⟩,⟨⟨21333145817647381553199310844,21333145817647381553702612468⟩,⟨0,0⟩⟩,⟨⟨20558970745855790589164685613,20558970745855790589653383046⟩,⟨0,0⟩⟩,⟨⟨19773682109448918853263572721,19773682109448918853730636086⟩,⟨0,0⟩⟩,⟨⟨18993782147908377701573784515,18993782147908377702020164072⟩,⟨0,0⟩⟩,⟨⟨18202277460336165347179332492,18202277460336165347609571938⟩,⟨0,0⟩⟩,⟨⟨17417186310553865865056932525,17417186310553865865465506063⟩,⟨0,0⟩⟩,⟨⟨16619869927399128444156926255,16619869927399128444548406607⟩,⟨0,0⟩⟩,⟨⟨15830143023134495959034883511,15830143023134495959409458062⟩,⟨0,0⟩⟩,⟨⟨15027400576370959043254456816,15027400576370959043607302595⟩,⟨0,0⟩⟩,⟨⟨14233622917787253604291895928,14233622917787253604626770603⟩,⟨0,0⟩⟩,⟨⟨13425810750168309643338063720,13425810750168309643654344652⟩,⟨0,0⟩⟩]
noncomputable def column0_1_r4_15 : Fin 16 → CBox := ![⟨⟨12628609778658563396154894359,12628609778658563396452060432⟩,⟨0,0⟩⟩,⟨⟨11816037574120999655507824155,11816037574120999655785161813⟩,⟨0,0⟩⟩,⟨⟨11016105370468202635702607352,11016105370468202635960139008⟩,⟨0,0⟩⟩,⟨⟨10199005767294368563435971558,10199005767294368563675043583⟩,⟨0,0⟩⟩,⟨⟨9397139786710079455022300696,9397139786710079455242626929⟩,⟨0,0⟩⟩,⟨⟨8575610971858887400784313139,8575610971858887400985058594⟩,⟨0,0⟩⟩,⟨⟨7772795199553046530766390537,7772795199553046530947422277⟩,⟨0,0⟩⟩,⟨⟨6946681160825382600970077797,6946681160825382601132359888⟩,⟨0,0⟩⟩,⟨⟨6144266891980870640401838545,6144266891980870640544853969⟩,⟨0,0⟩⟩,⟨⟨5312871584142202226591248655,5312871584142202226714544867⟩,⟨0,0⟩⟩,⟨⟨4513049635508617835829336327,4513049635508617835933432919⟩,⟨0,0⟩⟩,⟨⟨3674306216098628386545207360,3674306216098628386629551179⟩,⟨0,0⟩⟩,⟨⟨2881684212734911626999212952,2881684212734911627064553436⟩,⟨0,0⟩⟩,⟨⟨2028828991927087213822065804,2028828991927087213867556772⟩,⟨0,0⟩⟩,⟨⟨1258528894059035436928397235,1258528894059035436954898614⟩,⟨0,0⟩⟩,⟨⟨357553169748046630694215770,357553169748046630700711430⟩,⟨0,0⟩⟩]
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein0
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N1_right
noncomputable def t0 : RBox := {lo := 3010659550390303898621260289067, hi := 3010659550390480643209021776036}
noncomputable def t1 : RBox := {lo := -1157514538053939177724331753156, hi := -1157514538053536044087787283906}
noncomputable def t2 : RBox := {lo := -4083980829144199815552047121103, hi := -4083980829143671848176401706360}
noncomputable def t3 : RBox := {lo := 5721821381827118436337229302358, hi := 5721821381827687689264449589910}
noncomputable def t4 : RBox := {lo := -5382937070567010163413286437938, hi := -5382937070566575703506296564245}
noncomputable def t5 : RBox := {lo := 5253869407757627792877906430708, hi := 5253869407757964053467863760797}
noncomputable def t6 : RBox := {lo := -4661177298176000350739551351826, hi := -4661177298175791351040369632539}
noncomputable def t7 : RBox := {lo := 3374880889767393803869957738866, hi := 3374880889767507686009309906298}
noncomputable def t8 : RBox := {lo := -2010835960397130498414037786335, hi := -2010835960397074580873968573056}
noncomputable def t9 : RBox := {lo := 1018772257458285554425588694868, hi := 1018772257458309724068594789857}
noncomputable def t10 : RBox := {lo := -448722651349900756596575570102, hi := -448722651349891193108893116955}
noncomputable def t11 : RBox := {lo := 173606185176861026422696113900, hi := 173606185176864469860234569222}
noncomputable def t12 : RBox := {lo := -59507280908054413476215557022, hi := -59507280908053273606054575733}
noncomputable def t13 : RBox := {lo := 18383711669706433117720700424, hi := 18383711669706782326150549042}
noncomputable def t14 : RBox := {lo := -5280308198453700154466861404, hi := -5280308198453600612036277149}
noncomputable def t15 : RBox := {lo := 1468750860697749988104331417, hi := 1468750860697776464442125617}
noncomputable def t16 : RBox := {lo := -408586155659153146991480533, hi := -408586155659146522856268285}
noncomputable def t17 : RBox := {lo := 114108058606255134053354090, hi := 114108058606256695231919493}
noncomputable def t18 : RBox := {lo := -31289156184766260600739793, hi := -31289156184765912884567838}
noncomputable def t19 : RBox := {lo := 8193300540967235684014113, hi := 8193300540967309215535189}
noncomputable def t20 : RBox := {lo := -2010567823212377569297526, hi := -2010567823212362778860796}
noncomputable def t21 : RBox := {lo := 458686901207641578218607, hi := 458686901207644417814637}
noncomputable def t22 : RBox := {lo := -97262997565299989711617, hi := -97262997565299469091222}
noncomputable def t23 : RBox := {lo := 19253022017069823168490, hi := 19253022017069914774625}
noncomputable def t24 : RBox := {lo := -3582895898254668588208, hi := -3582895898254653101891}
noncomputable def t25 : RBox := {lo := 632382829782203366350, hi := 632382829782205884770}
noncomputable def t26 : RBox := {lo := -106912686730081946069, hi := -106912686730081550688}
noncomputable def t27 : RBox := {lo := 17487194279363975319, hi := 17487194279364035379}
noncomputable def t28 : RBox := {lo := -2791162666881053465, hi := -2791162666881044618}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
end SharpPlanar.Bernstein0

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein1
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 1763035019179741583475524811551, hi := 1763035019180016298943129538706}
noncomputable def t1 : RBox := {lo := -1589948320085958454589340602391, hi := -1589948320085516608921108133404}
noncomputable def t2 : RBox := {lo := -516651337560567654075495423230, hi := -516651337560039257667266488754}
noncomputable def t3 : RBox := {lo := 801784442360821482964379328962, hi := 801784442361316154786389263566}
noncomputable def t4 : RBox := {lo := 154911090581499165263164190010, hi := 154911090581888673933835026952}
noncomputable def t5 : RBox := {lo := -621940417853192215857733651016, hi := -621940417852914747141806167349}
noncomputable def t6 : RBox := {lo := 413994558940119903448888763146, hi := 413994558940310059129363612600}
noncomputable def t7 : RBox := {lo := 19074696079656669206920597865, hi := 19074696079776231501906104084}
noncomputable def t8 : RBox := {lo := -209797788981833789732473398312, hi := -209797788981766874195519719747}
noncomputable def t9 : RBox := {lo := 112480352673426549289171735150, hi := 112480352673462599384311698547}
noncomputable def t10 : RBox := {lo := 17790286685661893946485983686, hi := 17790286685680409469069298980}
noncomputable def t11 : RBox := {lo := -51140060085380105627978919119, hi := -51140060085370396211299625973}
noncomputable def t12 : RBox := {lo := 30152114990247550907852423187, hi := 30152114990252585641102423293}
noncomputable def t13 : RBox := {lo := -11046979774555862378193581022, hi := -11046979774553308340642151448}
noncomputable def t14 : RBox := {lo := 5162769573346517541969431140, hi := 5162769573347768927435120444}
noncomputable def t15 : RBox := {lo := -4403592368600343358290555103, hi := -4403592368599751747625958426}
noncomputable def t16 : RBox := {lo := 3488754170411527892798534312, hi := 3488754170411794564206431519}
noncomputable def t17 : RBox := {lo := -2061999144534369104910251530, hi := -2061999144534253902924316023}
noncomputable def t18 : RBox := {lo := 924499542799954635228891164, hi := 924499542800002002996525523}
noncomputable def t19 : RBox := {lo := -324455201683265947638790714, hi := -324455201683247345135613693}
noncomputable def t20 : RBox := {lo := 91545119069663452170116028, hi := 91545119069670434926977076}
noncomputable def t21 : RBox := {lo := -22045524796855351856240072, hi := -22045524796852843918995093}
noncomputable def t22 : RBox := {lo := 5609036036619128155670574, hi := 5609036036619991439920331}
noncomputable def t23 : RBox := {lo := -2109415754424522019037564, hi := -2109415754424236315411121}
noncomputable def t24 : RBox := {lo := 1058619222603894933722271, hi := 1058619222603986036418624}
noncomputable def t25 : RBox := {lo := -521543548658586339883345, hi := -521543548658558139400882}
noncomputable def t26 : RBox := {lo := 227865089432252726638814, hi := 227865089432261341607778}
noncomputable def t27 : RBox := {lo := -88178579406599415888153, hi := -88178579406596665859095}
noncomputable def t28 : RBox := {lo := 30745284988016099645406, hi := 30745284988017150506141}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 1748076608800213996526705081841, hi := 1748076608800676585401726848184}
noncomputable def t1 : RBox := {lo := -2566936845787339703052147652281, hi := -2566936845786754539193231840479}
noncomputable def t2 : RBox := {lo := 788015125822514376363896825203, hi := 788015125823082517645739465582}
noncomputable def t3 : RBox := {lo := 801473329179703242055848542511, hi := 801473329180161348230600379273}
noncomputable def t4 : RBox := {lo := -989619402545820147705823690132, hi := -989619402545488651469392575143}
noncomputable def t5 : RBox := {lo := 511302174796620577486891691928, hi := 511302174796849928637520657558}
noncomputable def t6 : RBox := {lo := 12583790543309548381913794509, hi := 12583790543454410324477615593}
noncomputable def t7 : RBox := {lo := -215395302916849649773894154097, hi := -215395302916768433511783198780}
noncomputable def t8 : RBox := {lo := 113396156120500350094090807216, hi := 113396156120544112539067936038}
noncomputable def t9 : RBox := {lo := 20032974768048632949798581891, hi := 20032974768071102912263638250}
noncomputable def t10 : RBox := {lo := -53038356483437408213364385242, hi := -53038356483425632327696911781}
noncomputable def t11 : RBox := {lo := 30716895649799357063629917613, hi := 30716895649805459499645368830}
noncomputable def t12 : RBox := {lo := -10938471405241648612681814823, hi := -10938471405238554263991531056}
noncomputable def t13 : RBox := {lo := 5042761956922174978190354586, hi := 5042761956923690588993795146}
noncomputable def t14 : RBox := {lo := -4434420475855080999677896484, hi := -4434420475854364524811789121}
noncomputable def t15 : RBox := {lo := 3581722126421433399160583268, hi := 3581722126421756363452697623}
noncomputable def t16 : RBox := {lo := -2135390667226566009319078920, hi := -2135390667226426459202021410}
noncomputable def t17 : RBox := {lo := 961417521058673443420458188, hi := 961417521058730840977265561}
noncomputable def t18 : RBox := {lo := -338082901303105091570767255, hi := -338082901303082538300085402}
noncomputable def t19 : RBox := {lo := 95488672852492451082865915, hi := 95488672852500922821227300}
noncomputable def t20 : RBox := {lo := -23066020529813207384913554, hi := -23066020529810161612111032}
noncomputable def t21 : RBox := {lo := 5944787904485716633364017, hi := 5944787904486766455540668}
noncomputable def t22 : RBox := {lo := -2277348885376867519397703, hi := -2277348885376519471605148}
noncomputable def t23 : RBox := {lo := 1149887104482546949859620, hi := 1149887104482658163684470}
noncomputable def t24 : RBox := {lo := -565156860402344662984212, hi := -565156860402310176104551}
noncomputable def t25 : RBox := {lo := 245650501084249431557409, hi := 245650501084259953858200}
noncomputable def t26 : RBox := {lo := -94467326662983615864608, hi := -94467326662980300844301}
noncomputable def t27 : RBox := {lo := 32713979065011183591439, hi := 32713979065012398252319}
noncomputable def t28 : RBox := {lo := -10364206612527697121435, hi := -10364206612527075581675}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N1_left
noncomputable def t0 : RBox := {lo := 1748076608800213996526705081841, hi := 1748076608800676585401726848184}
noncomputable def t1 : RBox := {lo := 1283468422893377269596615920239, hi := 1283468422893669851526073826141}
noncomputable def t2 : RBox := {lo := 197003781455628594090974206300, hi := 197003781455770629411434866396}
noncomputable def t3 : RBox := {lo := -100184166147520168528825047410, hi := -100184166147462905256981067813}
noncomputable def t4 : RBox := {lo := -61851212659113759231613980634, hi := -61851212659093040716837035946}
noncomputable def t5 : RBox := {lo := -15978192962401560269922520549, hi := -15978192962394393046465365372}
noncomputable def t6 : RBox := {lo := 196621727239211693467403039, hi := 196621727241475161319962744}
noncomputable def t7 : RBox := {lo := 1682775804037253386810806240, hi := 1682775804037887888858548079}
noncomputable def t8 : RBox := {lo := 442953734845704492555042215, hi := 442953734845875439605734126}
noncomputable def t9 : RBox := {lo := -39126903843888872875514919, hi := -39126903843844986230075355}
noncomputable def t10 : RBox := {lo := -51795270003356843958363658, hi := -51795270003345344070016515}
noncomputable def t11 : RBox := {lo := -14998484204006572021311216, hi := -14998484204003592316225545}
noncomputable def t12 : RBox := {lo := -2670525245420324368330522, hi := -2670525245419568912107307}
noncomputable def t13 : RBox := {lo := -615571527944786448851782, hi := -615571527944601437767377}
noncomputable def t14 : RBox := {lo := -270655546622014221171747, hi := -270655546621970491016344}
noncomputable def t15 : RBox := {lo := -109305484815117076521384, hi := -109305484815107220433367}
noncomputable def t16 : RBox := {lo := -32583475757241302632433, hi := -32583475757239173266632}
noncomputable def t17 : RBox := {lo := -7335033577413412788218, hi := -7335033577412974879611}
noncomputable def t18 : RBox := {lo := -1289683919155521742138, hi := -1289683919155435708237}
noncomputable def t19 : RBox := {lo := -182130189614297719615, hi := -182130189614281561055}
noncomputable def t20 : RBox := {lo := -21997471360982139001, hi := -21997471360979234325}
noncomputable def t21 : RBox := {lo := -2834695770495780209, hi := -2834695770495279614}
noncomputable def t22 : RBox := {lo := -542962285370079880, hi := -542962285369996898}
noncomputable def t23 : RBox := {lo := -137077224788982650, hi := -137077224788969391}
noncomputable def t24 : RBox := {lo := -33685973906656782, hi := -33685973906654726}
noncomputable def t25 : RBox := {lo := -7320955428012013, hi := -7320955428011698}
noncomputable def t26 : RBox := {lo := -1407672862156982, hi := -1407672862156932}
noncomputable def t27 : RBox := {lo := -243738137669954, hi := -243738137669944}
noncomputable def t28 : RBox := {lo := -38609678344905, hi := -38609678344901}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein1

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein12
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein12
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 61451870782754334557887457376, hi := 61451870782926870143619619324}
noncomputable def t1 : RBox := {lo := -68392677232393836247174386897, hi := -68392677232327173032422620753}
noncomputable def t2 : RBox := {lo := 15351330037314008013857284244, hi := 15351330037333596654915174042}
noncomputable def t3 : RBox := {lo := 6019219521564652454054716063, hi := 6019219521569285273348680292}
noncomputable def t4 : RBox := {lo := -2207469923573222124698097481, hi := -2207469923572305961399924704}
noncomputable def t5 : RBox := {lo := -172201938830744301018145682, hi := -172201938830588617881209139}
noncomputable def t6 : RBox := {lo := 114346374233584744018950159, hi := 114346374233607945462155430}
noncomputable def t7 : RBox := {lo := 32497956112314523873831, hi := 32497956115395410721941}
noncomputable def t8 : RBox := {lo := -3241078729847996661402522, hi := -3241078729847627454098318}
noncomputable def t9 : RBox := {lo := 122657991969313412264091, hi := 122657991969353773383334}
noncomputable def t10 : RBox := {lo := 57601146639564352844449, hi := 57601146639568416489346}
noncomputable def t11 : RBox := {lo := -3830130818471174413470, hi := -3830130818470794033735}
noncomputable def t12 : RBox := {lo := -171396147550665061348791, hi := 171396147550665061348791}
noncomputable def t13 : RBox := {lo := -20540279013060288964123, hi := 20540279013060288964123}
noncomputable def t14 : RBox := {lo := -2370812092565497112264, hi := 2370812092565497112264}
noncomputable def t15 : RBox := {lo := -263953881363605769697, hi := 263953881363605769697}
noncomputable def t16 : RBox := {lo := -28365989397522196385, hi := 28365989397522196385}
noncomputable def t17 : RBox := {lo := -2943072604808163227, hi := 2943072604808163227}
noncomputable def t18 : RBox := {lo := -294818953479539848, hi := 294818953479539848}
noncomputable def t19 : RBox := {lo := -28516436648066880, hi := 28516436648066880}
noncomputable def t20 : RBox := {lo := -2663938389153873, hi := 2663938389153873}
noncomputable def t21 : RBox := {lo := -240457452818595, hi := 240457452818595}
noncomputable def t22 : RBox := {lo := -20985905895579, hi := 20985905895579}
noncomputable def t23 : RBox := {lo := -1772419477128, hi := 1772419477128}
noncomputable def t24 : RBox := {lo := -145009275090, hi := 145009275090}
noncomputable def t25 : RBox := {lo := -11505508624, hi := 11505508624}
noncomputable def t26 : RBox := {lo := -886376938, hi := 886376938}
noncomputable def t27 : RBox := {lo := -66385150, hi := 66385150}
noncomputable def t28 : RBox := {lo := -4839517, hi := 4839517}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 57107874017072128817429474713, hi := 57107874017213800199224982736}
noncomputable def t1 : RBox := {lo := -64102648638575682381800867583, hi := -64102648638520946701470089508}
noncomputable def t2 : RBox := {lo := 14881897462067047697700182100, hi := 14881897462083132231575770777}
noncomputable def t3 : RBox := {lo := 5451874784449207388662781310, hi := 5451874784453011827281267286}
noncomputable def t4 : RBox := {lo := -2107615803192218289586973149, hi := -2107615803191465834166763822}
noncomputable def t5 : RBox := {lo := -138560400336620494335049796, hi := -138560400336492601637852046}
noncomputable def t6 : RBox := {lo := 108003698222192452161017401, hi := 108003698222211518818240316}
noncomputable def t7 : RBox := {lo := -1168490931924759867310974, hi := -1168490931922226511909750}
noncomputable def t8 : RBox := {lo := -3019144120641077049858858, hi := -3019144120640773143387300}
noncomputable def t9 : RBox := {lo := 151855211936327173158757, hi := 151855211936360455689282}
noncomputable def t10 : RBox := {lo := 52531744323438884876666, hi := 52531744323442246456653}
noncomputable def t11 : RBox := {lo := -4347157169218591395576, hi := -4347157169218274979164}
noncomputable def t12 : RBox := {lo := -171396147550665061348791, hi := 171396147550665061348791}
noncomputable def t13 : RBox := {lo := -20540279013060288964123, hi := 20540279013060288964123}
noncomputable def t14 : RBox := {lo := -2370812092565497112264, hi := 2370812092565497112264}
noncomputable def t15 : RBox := {lo := -263953881363605769697, hi := 263953881363605769697}
noncomputable def t16 : RBox := {lo := -28365989397522196385, hi := 28365989397522196385}
noncomputable def t17 : RBox := {lo := -2943072604808163227, hi := 2943072604808163227}
noncomputable def t18 : RBox := {lo := -294818953479539848, hi := 294818953479539848}
noncomputable def t19 : RBox := {lo := -28516436648066880, hi := 28516436648066880}
noncomputable def t20 : RBox := {lo := -2663938389153873, hi := 2663938389153873}
noncomputable def t21 : RBox := {lo := -240457452818595, hi := 240457452818595}
noncomputable def t22 : RBox := {lo := -20985905895579, hi := 20985905895579}
noncomputable def t23 : RBox := {lo := -1772419477128, hi := 1772419477128}
noncomputable def t24 : RBox := {lo := -145009275090, hi := 145009275090}
noncomputable def t25 : RBox := {lo := -11505508624, hi := 11505508624}
noncomputable def t26 : RBox := {lo := -886376938, hi := 886376938}
noncomputable def t27 : RBox := {lo := -66385150, hi := 66385150}
noncomputable def t28 : RBox := {lo := -4839517, hi := 4839517}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 61451870782754334557887457376, hi := 61451870782926870143619619324}
noncomputable def t1 : RBox := {lo := 205178031696981519097267862259, hi := 205178031697181508741523160691}
noncomputable def t2 : RBox := {lo := 138161970335826072124715558198, hi := 138161970336002369894236566372}
noncomputable def t3 : RBox := {lo := -162518927082370702380414367864, hi := -162518927082245616259477333704}
noncomputable def t4 : RBox := {lo := -178805063809430992100545895936, hi := -178805063809356782873393901049}
noncomputable def t5 : RBox := {lo := 41845071135833034145133820814, hi := 41845071135870865147409400635}
noncomputable def t6 : RBox := {lo := 83358506816283278389814666047, hi := 83358506816300192241911307787}
noncomputable def t7 : RBox := {lo := -71073030024369763248884216, hi := -71073030017631863712068397}
noncomputable def t8 : RBox := {lo := -21264717546532706095461944382, hi := -21264717546530283726339066935}
noncomputable def t9 : RBox := {lo := -2414277255932790321504152666, hi := -2414277255931995893594107343}
noncomputable def t10 : RBox := {lo := 3401290107919635471111871538, hi := 3401290107919875425279358509}
noncomputable def t11 : RBox := {lo := 678496184099645750694136736, hi := 678496184099713133822869926}
noncomputable def t12 : RBox := {lo := -91086940050472990868262756351, hi := 91086940050472990868262756351}
noncomputable def t13 : RBox := {lo := -32747839256939319082147225590, hi := 32747839256939319082147225590}
noncomputable def t14 : RBox := {lo := -11339520743565903157545117223, hi := 11339520743565903157545117223}
noncomputable def t15 : RBox := {lo := -3787449695975412374043620960, hi := 3787449695975412374043620960}
noncomputable def t16 : RBox := {lo := -1221062831484096079059057587, hi := 1221062831484096079059057587}
noncomputable def t17 : RBox := {lo := -380068875905760782769548654, hi := 380068875905760782769548654}
noncomputable def t18 : RBox := {lo := -114218903123511579077843282, hi := 114218903123511579077843282}
noncomputable def t19 : RBox := {lo := -33143555492194773979714580, hi := 33143555492194773979714580}
noncomputable def t20 : RBox := {lo := -9288578820526788622989364, hi := 9288578820526788622989364}
noncomputable def t21 : RBox := {lo := -2515269886776208955260010, hi := 2515269886776208955260010}
noncomputable def t22 : RBox := {lo := -658559963858000548233917, hi := 658559963858000548233917}
noncomputable def t23 : RBox := {lo := -166861203791677917241811, hi := 166861203791677917241811}
noncomputable def t24 : RBox := {lo := -40954902349054626329048, hi := 40954902349054626329048}
noncomputable def t25 : RBox := {lo := -9748486402679208977336, hi := 9748486402679208977336}
noncomputable def t26 : RBox := {lo := -2253051248616112321678, hi := 2253051248616112321678}
noncomputable def t27 : RBox := {lo := -506226427008888682575, hi := 506226427008888682575}
noncomputable def t28 : RBox := {lo := -110712622742236369478, hi := 110712622742236369478}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 57107874017072128817429474713, hi := 57107874017213800199224982736}
noncomputable def t1 : RBox := {lo := 192307945915562840104410268524, hi := 192307945915727047145402602749}
noncomputable def t2 : RBox := {lo := 133937077158603429279301638906, hi := 133937077158748190084181936993}
noncomputable def t3 : RBox := {lo := -147200619180231319336594216719, hi := -147200619180128599493895095383}
noncomputable def t4 : RBox := {lo := -170716880058569681456544825004, hi := -170716880058508732567507869597}
noncomputable def t5 : RBox := {lo := 33670177281767702197998047337, hi := 33670177281798780123417100315}
noncomputable def t6 : RBox := {lo := 78734696003978297625381685420, hi := 78734696003992197218497190068}
noncomputable def t7 : RBox := {lo := 2555489668113909381546624582, hi := 2555489668119449829809098293}
noncomputable def t8 : RBox := {lo := -19808604575526106524123963469, hi := -19808604575524112593764077504}
noncomputable def t9 : RBox := {lo := -2988966136543382849332127188, hi := -2988966136542727749283831868}
noncomputable def t10 : RBox := {lo := 3101946970554742713082281773, hi := 3101946970554941211018878432}
noncomputable def t11 : RBox := {lo := 770085851055509757734031624, hi := 770085851055565809952062230}
noncomputable def t12 : RBox := {lo := -91086940050472990868262756351, hi := 91086940050472990868262756351}
noncomputable def t13 : RBox := {lo := -32747839256939319082147225590, hi := 32747839256939319082147225590}
noncomputable def t14 : RBox := {lo := -11339520743565903157545117223, hi := 11339520743565903157545117223}
noncomputable def t15 : RBox := {lo := -3787449695975412374043620960, hi := 3787449695975412374043620960}
noncomputable def t16 : RBox := {lo := -1221062831484096079059057587, hi := 1221062831484096079059057587}
noncomputable def t17 : RBox := {lo := -380068875905760782769548654, hi := 380068875905760782769548654}
noncomputable def t18 : RBox := {lo := -114218903123511579077843282, hi := 114218903123511579077843282}
noncomputable def t19 : RBox := {lo := -33143555492194773979714580, hi := 33143555492194773979714580}
noncomputable def t20 : RBox := {lo := -9288578820526788622989364, hi := 9288578820526788622989364}
noncomputable def t21 : RBox := {lo := -2515269886776208955260010, hi := 2515269886776208955260010}
noncomputable def t22 : RBox := {lo := -658559963858000548233917, hi := 658559963858000548233917}
noncomputable def t23 : RBox := {lo := -166861203791677917241811, hi := 166861203791677917241811}
noncomputable def t24 : RBox := {lo := -40954902349054626329048, hi := 40954902349054626329048}
noncomputable def t25 : RBox := {lo := -9748486402679208977336, hi := 9748486402679208977336}
noncomputable def t26 : RBox := {lo := -2253051248616112321678, hi := 2253051248616112321678}
noncomputable def t27 : RBox := {lo := -506226427008888682575, hi := 506226427008888682575}
noncomputable def t28 : RBox := {lo := -110712622742236369478, hi := 110712622742236369478}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein12

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein13
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 29821224063817276671137623802, hi := 29821224063989662876308108665}
noncomputable def t1 : RBox := {lo := 22083628749871870953822056461, hi := 22083628750005079269001806055}
noncomputable def t2 : RBox := {lo := -39549591852473639695565740161, hi := -39549591852395356995595025794}
noncomputable def t3 : RBox := {lo := -16287987057975874090764622194, hi := -16287987057938847631614690962}
noncomputable def t4 : RBox := {lo := 21959161406173820862327710701, hi := 21959161406188463670297247761}
noncomputable def t5 : RBox := {lo := 2080229291790070133000241838, hi := 2080229291795045662057462032}
noncomputable def t6 : RBox := {lo := -4849327652081585517855136652, hi := -4849327652080103035441991903}
noncomputable def t7 : RBox := {lo := 70417611179575556189134935, hi := 70417611179969016957147313}
noncomputable def t8 : RBox := {lo := 568327665836439860746004599, hi := 568327665836534054320712239}
noncomputable def t9 : RBox := {lo := -39105720212374332738407046, hi := -39105720212353781625172406}
noncomputable def t10 : RBox := {lo := -40204387991544782970317224, hi := -40204387991540660187315315}
noncomputable def t11 : RBox := {lo := -2531115368513107029833780037, hi := 2531115368513107029833780037}
noncomputable def t12 : RBox := {lo := -617291382224693317143528265, hi := 617291382224693317143528265}
noncomputable def t13 : RBox := {lo := -144478140411823014312463399, hi := 144478140411823014312463399}
noncomputable def t14 : RBox := {lo := -32567611871130225775617023, hi := 32567611871130225775617023}
noncomputable def t15 : RBox := {lo := -7086462145518744700765859, hi := 7086462145518744700765859}
noncomputable def t16 : RBox := {lo := -1490272985556831369284206, hi := 1490272985556831369284206}
noncomputable def t17 : RBox := {lo := -303042818377332642491714, hi := 303042818377332642491714}
noncomputable def t18 : RBox := {lo := -59589010613871900078267, hi := 59589010613871900078267}
noncomputable def t19 : RBox := {lo := -11329372415748521439348, hi := 11329372415748521439348}
noncomputable def t20 : RBox := {lo := -2082539517045679030472, hi := 2082539517045679030472}
noncomputable def t21 : RBox := {lo := -370140407122910181103, hi := 370140407122910181103}
noncomputable def t22 : RBox := {lo := -63628917450002357168, hi := 63628917450002357168}
noncomputable def t23 : RBox := {lo := -10584744548565259465, hi := 10584744548565259465}
noncomputable def t24 : RBox := {lo := -1705111562507517738, hi := 1705111562507517738}
noncomputable def t25 : RBox := {lo := -266227122488009142, hi := 266227122488009142}
noncomputable def t26 : RBox := {lo := -40328799510286982, hi := 40328799510286982}
noncomputable def t27 : RBox := {lo := -5933603166316064, hi := 5933603166316064}
noncomputable def t28 : RBox := {lo := -848915492766886, hi := 848915492766886}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 27223491618073330399183537660, hi := 27223491618214876053585952206}
noncomputable def t1 : RBox := {lo := 19729896933860661043685660522, hi := 19729896933970032198365550671}
noncomputable def t2 : RBox := {lo := -36342515520849776680311370050, hi := -36342515520785500491121131397}
noncomputable def t3 : RBox := {lo := -14219450044092494594679345116, hi := -14219450044062091017583973631}
noncomputable def t4 : RBox := {lo := 20187768107909957201160455486, hi := 20187768107921981948148537922}
noncomputable def t5 : RBox := {lo := 1510198691851033269263384770, hi := 1510198691855119706691150416}
noncomputable def t6 : RBox := {lo := -4407077813198705281040618902, hi := -4407077813197487485882322444}
noncomputable def t7 : RBox := {lo := 156355683435983820654671470, hi := 156355683436307124120191272}
noncomputable def t8 : RBox := {lo := 505401686124750801873813659, hi := 505401686124828236400194270}
noncomputable def t9 : RBox := {lo := -47651784141944797773798389, hi := -47651784141927889600352125}
noncomputable def t10 : RBox := {lo := -34368228429466291474973984, hi := -34368228429462894776612165}
noncomputable def t11 : RBox := {lo := -2531115368513107029833780037, hi := 2531115368513107029833780037}
noncomputable def t12 : RBox := {lo := -617291382224693317143528265, hi := 617291382224693317143528265}
noncomputable def t13 : RBox := {lo := -144478140411823014312463399, hi := 144478140411823014312463399}
noncomputable def t14 : RBox := {lo := -32567611871130225775617023, hi := 32567611871130225775617023}
noncomputable def t15 : RBox := {lo := -7086462145518744700765859, hi := 7086462145518744700765859}
noncomputable def t16 : RBox := {lo := -1490272985556831369284206, hi := 1490272985556831369284206}
noncomputable def t17 : RBox := {lo := -303042818377332642491714, hi := 303042818377332642491714}
noncomputable def t18 : RBox := {lo := -59589010613871900078267, hi := 59589010613871900078267}
noncomputable def t19 : RBox := {lo := -11329372415748521439348, hi := 11329372415748521439348}
noncomputable def t20 : RBox := {lo := -2082539517045679030472, hi := 2082539517045679030472}
noncomputable def t21 : RBox := {lo := -370140407122910181103, hi := 370140407122910181103}
noncomputable def t22 : RBox := {lo := -63628917450002357168, hi := 63628917450002357168}
noncomputable def t23 : RBox := {lo := -10584744548565259465, hi := 10584744548565259465}
noncomputable def t24 : RBox := {lo := -1705111562507517738, hi := 1705111562507517738}
noncomputable def t25 : RBox := {lo := -266227122488009142, hi := 266227122488009142}
noncomputable def t26 : RBox := {lo := -40328799510286982, hi := 40328799510286982}
noncomputable def t27 : RBox := {lo := -5933603166316064, hi := 5933603166316064}
noncomputable def t28 : RBox := {lo := -848915492766886, hi := 848915492766886}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 29821224063817276671137623802, hi := 29821224063989662876308108665}
noncomputable def t1 : RBox := {lo := -11041814375002539634500903028, hi := -11041814374935935476911028230}
noncomputable def t2 : RBox := {lo := -9887397963118409923891435041, hi := -9887397963098839248898756448}
noncomputable def t3 : RBox := {lo := 2035998382242355953951836370, hi := 2035998382246984261345577775}
noncomputable def t4 : RBox := {lo := 1372447587885863803895481918, hi := 1372447587886778979393577986}
noncomputable def t5 : RBox := {lo := -65007165368595176939295689, hi := -65007165368439691656257557}
noncomputable def t6 : RBox := {lo := -75770744563774773716486511, hi := -75770744563751609928781123}
noncomputable def t7 : RBox := {lo := -550137587343507944977714, hi := -550137587340434032727616}
noncomputable def t8 : RBox := {lo := 2220029944673593206039080, hi := 2220029944673961149690283}
noncomputable def t9 : RBox := {lo := 76378359789753479736664, hi := 76378359789793618629702}
noncomputable def t10 : RBox := {lo := -39262097647992952119451, hi := -39262097647988925964175}
noncomputable def t11 : RBox := {lo := -1235896176031790541911026, hi := 1235896176031790541911026}
noncomputable def t12 : RBox := {lo := -150705903863450516880745, hi := 150705903863450516880745}
noncomputable def t13 : RBox := {lo := -17636491749490114051815, hi := 17636491749490114051815}
noncomputable def t14 : RBox := {lo := -1987769279243788194313, hi := 1987769279243788194313}
noncomputable def t15 : RBox := {lo := -216261662155723410058, hi := 216261662155723410058}
noncomputable def t16 : RBox := {lo := -22739761132153798970, hi := 22739761132153798970}
noncomputable def t17 : RBox := {lo := -2312033221262608662, hi := 2312033221262608662}
noncomputable def t18 : RBox := {lo := -227314035850036240, hi := 227314035850036240}
noncomputable def t19 : RBox := {lo := -21609062987801593, hi := 21609062987801593}
noncomputable def t20 : RBox := {lo := -1986064450307540, hi := 1986064450307540}
noncomputable def t21 : RBox := {lo := -176496699868637, hi := 176496699868637}
noncomputable def t22 : RBox := {lo := -15170316088201, hi := 15170316088201}
noncomputable def t23 : RBox := {lo := -1261799877711, hi := 1261799877711}
noncomputable def t24 : RBox := {lo := -101632568986, hi := 101632568986}
noncomputable def t25 : RBox := {lo := -7934186533, hi := 7934186533}
noncomputable def t26 : RBox := {lo := -600945943, hi := 600945943}
noncomputable def t27 : RBox := {lo := -44208789, hi := 44208789}
noncomputable def t28 : RBox := {lo := -3162457, hi := 3162457}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 27223491618073330399183537660, hi := 27223491618214876053585952206}
noncomputable def t1 : RBox := {lo := -9864948466985016099182775336, hi := -9864948466930330521842830261}
noncomputable def t2 : RBox := {lo := -9085628880212444170077842513, hi := -9085628880196375122780282849}
noncomputable def t3 : RBox := {lo := 1777431255507761377197996703, hi := 1777431255511561824334918140}
noncomputable def t4 : RBox := {lo := 1261735506744372325072528467, hi := 1261735506745123871759283621}
noncomputable def t5 : RBox := {lo := -47193709120472490834098451, hi := -47193709120344789664480774}
noncomputable def t6 : RBox := {lo := -68860590831229770016259671, hi := -68860590831210741966911288}
noncomputable def t7 : RBox := {lo := -1221528776846149407188995, hi := -1221528776843623598864620}
noncomputable def t8 : RBox := {lo := 1974225336424807819819584, hi := 1974225336425110298438259}
noncomputable def t9 : RBox := {lo := 93069890902202909375687, hi := 93069890902235933151950}
noncomputable def t10 : RBox := {lo := -33562723075650675268530, hi := -33562723075647358180285}
noncomputable def t11 : RBox := {lo := -1235896176031790541911026, hi := 1235896176031790541911026}
noncomputable def t12 : RBox := {lo := -150705903863450516880745, hi := 150705903863450516880745}
noncomputable def t13 : RBox := {lo := -17636491749490114051815, hi := 17636491749490114051815}
noncomputable def t14 : RBox := {lo := -1987769279243788194313, hi := 1987769279243788194313}
noncomputable def t15 : RBox := {lo := -216261662155723410058, hi := 216261662155723410058}
noncomputable def t16 : RBox := {lo := -22739761132153798970, hi := 22739761132153798970}
noncomputable def t17 : RBox := {lo := -2312033221262608662, hi := 2312033221262608662}
noncomputable def t18 : RBox := {lo := -227314035850036240, hi := 227314035850036240}
noncomputable def t19 : RBox := {lo := -21609062987801593, hi := 21609062987801593}
noncomputable def t20 : RBox := {lo := -1986064450307540, hi := 1986064450307540}
noncomputable def t21 : RBox := {lo := -176496699868637, hi := 176496699868637}
noncomputable def t22 : RBox := {lo := -15170316088201, hi := 15170316088201}
noncomputable def t23 : RBox := {lo := -1261799877711, hi := 1261799877711}
noncomputable def t24 : RBox := {lo := -101632568986, hi := 101632568986}
noncomputable def t25 : RBox := {lo := -7934186533, hi := 7934186533}
noncomputable def t26 : RBox := {lo := -600945943, hi := 600945943}
noncomputable def t27 : RBox := {lo := -44208789, hi := 44208789}
noncomputable def t28 : RBox := {lo := -3162457, hi := 3162457}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein13

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein15
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 27159338010067260923830593872, hi := 27159338010239649859273041516}
noncomputable def t1 : RBox := {lo := -11320484761419235950371594400, hi := -11320484761352631784562848693}
noncomputable def t2 : RBox := {lo := -8502230164594066963161227126, hi := -8502230164574496715233605314}
noncomputable def t3 : RBox := {lo := 2261629607214195482483685067, hi := 2261629607218823517815143127}
noncomputable def t4 : RBox := {lo := 1152051916524554219581319778, hi := 1152051916525469280518389969}
noncomputable def t5 : RBox := {lo := -115425337124907146133229224, hi := -115425337124751698907305844}
noncomputable def t6 : RBox := {lo := -64675426596631346531142138, hi := -64675426596608193414916868}
noncomputable def t7 : RBox := {lo := 2693565504955469538077893, hi := 2693565504958540840601594}
noncomputable def t8 : RBox := {lo := 1966666077138055488418528, hi := 1966666077138422863829891}
noncomputable def t9 : RBox := {lo := -27993446524694652017937, hi := -27993446524654624976840}
noncomputable def t10 : RBox := {lo := -37120064623356127749744, hi := -37120064623352121715786}
noncomputable def t11 : RBox := {lo := -1061230630839543253842157, hi := 1061230630839543253842157}
noncomputable def t12 : RBox := {lo := -124676864188939402959787, hi := 124676864188939402959787}
noncomputable def t13 : RBox := {lo := -14011371607662972651343, hi := 14011371607662972651343}
noncomputable def t14 : RBox := {lo := -1513738773311503444352, hi := 1513738773311503444352}
noncomputable def t15 : RBox := {lo := -157824026550899286770, hi := 157824026550899286770}
noncomputable def t16 : RBox := {lo := -15922942750219540366, hi := 15922942750219540366}
noncomputable def t17 : RBox := {lo := -1557074307019053506, hi := 1557074307019053506}
noncomputable def t18 : RBox := {lo := -147690407521422312, hi := 147690407521422312}
noncomputable def t19 : RBox := {lo := -13589382730293059, hi := 13589382730293059}
noncomputable def t20 : RBox := {lo := -1212674233406933, hi := 1212674233406933}
noncomputable def t21 : RBox := {lo := -104912039047631, hi := 104912039047631}
noncomputable def t22 : RBox := {lo := -8796397165936, hi := 8796397165936}
noncomputable def t23 : RBox := {lo := -714679113149, hi := 714679113149}
noncomputable def t24 : RBox := {lo := -56267812699, hi := 56267812699}
noncomputable def t25 : RBox := {lo := -4293965936, hi := 4293965936}
noncomputable def t26 : RBox := {lo := -317759162, hi := 317759162}
noncomputable def t27 : RBox := {lo := -22816166, hi := 22816166}
noncomputable def t28 : RBox := {lo := -1590803, hi := 1590803}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 24406391988011399658015545144, hi := 24406391988152941714119318691}
noncomputable def t1 : RBox := {lo := -10158364509439971009191968223, hi := -10158364509385287802629848657}
noncomputable def t2 : RBox := {lo := -7619268723470759017201562337, hi := -7619268723454691155396574669}
noncomputable def t3 : RBox := {lo := 2015413053875911566127081405, hi := 2015413053879711524816992913}
noncomputable def t4 : RBox := {lo := 1028212877256464328670694083, hi := 1028212877257215704581882040}
noncomputable def t5 : RBox := {lo := -100423043534180200372301866, hi := -100423043534052550999890063}
noncomputable def t6 : RBox := {lo := -57061087266525712112476637, hi := -57061087266506697886050939}
noncomputable def t7 : RBox := {lo := 2205939157309565632757925, hi := 2205939157312088150031684}
noncomputable def t8 : RBox := {lo := 1701763119366142804354440, hi := 1701763119366444577258313}
noncomputable def t9 : RBox := {lo := -17393617252392906557029, hi := -17393617252360020512583}
noncomputable def t10 : RBox := {lo := -31120206315854971972018, hi := -31120206315851679538801}
noncomputable def t11 : RBox := {lo := -1061230630839543253842157, hi := 1061230630839543253842157}
noncomputable def t12 : RBox := {lo := -124676864188939402959787, hi := 124676864188939402959787}
noncomputable def t13 : RBox := {lo := -14011371607662972651343, hi := 14011371607662972651343}
noncomputable def t14 : RBox := {lo := -1513738773311503444352, hi := 1513738773311503444352}
noncomputable def t15 : RBox := {lo := -157824026550899286770, hi := 157824026550899286770}
noncomputable def t16 : RBox := {lo := -15922942750219540366, hi := 15922942750219540366}
noncomputable def t17 : RBox := {lo := -1557074307019053506, hi := 1557074307019053506}
noncomputable def t18 : RBox := {lo := -147690407521422312, hi := 147690407521422312}
noncomputable def t19 : RBox := {lo := -13589382730293059, hi := 13589382730293059}
noncomputable def t20 : RBox := {lo := -1212674233406933, hi := 1212674233406933}
noncomputable def t21 : RBox := {lo := -104912039047631, hi := 104912039047631}
noncomputable def t22 : RBox := {lo := -8796397165936, hi := 8796397165936}
noncomputable def t23 : RBox := {lo := -714679113149, hi := 714679113149}
noncomputable def t24 : RBox := {lo := -56267812699, hi := 56267812699}
noncomputable def t25 : RBox := {lo := -4293965936, hi := 4293965936}
noncomputable def t26 : RBox := {lo := -317759162, hi := 317759162}
noncomputable def t27 : RBox := {lo := -22816166, hi := 22816166}
noncomputable def t28 : RBox := {lo := -1590803, hi := 1590803}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 27159338010067260923830593872, hi := 27159338010239649859273041516}
noncomputable def t1 : RBox := {lo := 22640969522705263569125697386, hi := 22640969522838471900743188799}
noncomputable def t2 : RBox := {lo := -34008920658376267852644908504, hi := -34008920658297986860934421259}
noncomputable def t3 : RBox := {lo := -18093036857750588142521145009, hi := -18093036857713563859869480536}
noncomputable def t4 : RBox := {lo := 18432830664392867513301116460, hi := 18432830664407508488294239502}
noncomputable def t5 : RBox := {lo := 3693610787992054365033787027, hi := 3693610787997028676263335154}
noncomputable def t6 : RBox := {lo := -4139227302184406177993096771, hi := -4139227302182924378554679615}
noncomputable def t7 : RBox := {lo := -344776384634693227597004015, hi := -344776384634300100873970316}
noncomputable def t8 : RBox := {lo := 503466515747342205035143317, hi := 503466515747436253140452012}
noncomputable def t9 : RBox := {lo := 14332644620623167988142393, hi := 14332644620643661833183311}
noncomputable def t10 : RBox := {lo := -38010946174316674815737136, hi := -38010946174312572636965326}
noncomputable def t11 : RBox := {lo := -2173400331959384583868736519, hi := 2173400331959384583868736519}
noncomputable def t12 : RBox := {lo := -510676435717895794523285937, hi := 510676435717895794523285937}
noncomputable def t13 : RBox := {lo := -114781156209975071959800993, hi := 114781156209975071959800993}
noncomputable def t14 : RBox := {lo := -24801096061935672432257826, hi := 24801096061935672432257826}
noncomputable def t15 : RBox := {lo := -5171577702019867828849372, hi := 5171577702019867828849372}
noncomputable def t16 : RBox := {lo := -1043525976078387797403047, hi := 1043525976078387797403047}
noncomputable def t17 : RBox := {lo := -204088843569601381051700, hi := 204088843569601381051700}
noncomputable def t18 : RBox := {lo := -38716154189295730443609, hi := 38716154189295730443609}
noncomputable def t19 : RBox := {lo := -7124750292899887013175, hi := 7124750292899887013175}
noncomputable def t20 : RBox := {lo := -1271581096968907241704, hi := 1271581096968907241704}
noncomputable def t21 : RBox := {lo := -220016492512816141698, hi := 220016492512816141698}
noncomputable def t22 : RBox := {lo := -36894763818673297662, hi := 36894763818673297662}
noncomputable def t23 : RBox := {lo := -5995162925987219398, hi := 5995162925987219398}
noncomputable def t24 : RBox := {lo := -944017247492413777, hi := 944017247492413777}
noncomputable def t25 : RBox := {lo := -144081587984564201, hi := 144081587984564201}
noncomputable def t26 : RBox := {lo := -21324456348662756, hi := 21324456348662756}
noncomputable def t27 : RBox := {lo := -3062333875518606, hi := 3062333875518606}
noncomputable def t28 : RBox := {lo := -427027912874177, hi := 427027912874177}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 24406391988011399658015545144, hi := 24406391988152941714119318691}
noncomputable def t1 : RBox := {lo := 20316729018770575605259697314, hi := 20316729018879942018383936446}
noncomputable def t2 : RBox := {lo := -30477074893883036068806249346, hi := -30477074893818764621586298679}
noncomputable def t3 : RBox := {lo := -16123304431037692198535943297, hi := -16123304431007292529016651241}
noncomputable def t4 : RBox := {lo := 16451406036103429258731105339, hi := 16451406036115451273310112625}
noncomputable def t5 : RBox := {lo := 3213537393089681631996482034, hi := 3213537393093766411913659683}
noncomputable def t6 : RBox := {lo := -3651909585057645575198504713, hi := -3651909585056428664707260099}
noncomputable def t7 : RBox := {lo := -282360212135947283204055498, hi := -282360212135624400993014522}
noncomputable def t8 : RBox := {lo := 435651358557732557914736809, hi := 435651358557809811778127914}
noncomputable def t9 : RBox := {lo := 8905532033208330502442716, hi := 8905532033225168157198572}
noncomputable def t10 : RBox := {lo := -31867091267435491299346323, hi := -31867091267432119847732998}
noncomputable def t11 : RBox := {lo := -2173400331959384583868736519, hi := 2173400331959384583868736519}
noncomputable def t12 : RBox := {lo := -510676435717895794523285937, hi := 510676435717895794523285937}
noncomputable def t13 : RBox := {lo := -114781156209975071959800993, hi := 114781156209975071959800993}
noncomputable def t14 : RBox := {lo := -24801096061935672432257826, hi := 24801096061935672432257826}
noncomputable def t15 : RBox := {lo := -5171577702019867828849372, hi := 5171577702019867828849372}
noncomputable def t16 : RBox := {lo := -1043525976078387797403047, hi := 1043525976078387797403047}
noncomputable def t17 : RBox := {lo := -204088843569601381051700, hi := 204088843569601381051700}
noncomputable def t18 : RBox := {lo := -38716154189295730443609, hi := 38716154189295730443609}
noncomputable def t19 : RBox := {lo := -7124750292899887013175, hi := 7124750292899887013175}
noncomputable def t20 : RBox := {lo := -1271581096968907241704, hi := 1271581096968907241704}
noncomputable def t21 : RBox := {lo := -220016492512816141698, hi := 220016492512816141698}
noncomputable def t22 : RBox := {lo := -36894763818673297662, hi := 36894763818673297662}
noncomputable def t23 : RBox := {lo := -5995162925987219398, hi := 5995162925987219398}
noncomputable def t24 : RBox := {lo := -944017247492413777, hi := 944017247492413777}
noncomputable def t25 : RBox := {lo := -144081587984564201, hi := 144081587984564201}
noncomputable def t26 : RBox := {lo := -21324456348662756, hi := 21324456348662756}
noncomputable def t27 : RBox := {lo := -3062333875518606, hi := 3062333875518606}
noncomputable def t28 : RBox := {lo := -427027912874177, hi := 427027912874177}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein15

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein16
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 51063328972324674031030566552, hi := 51063328972497182379882261968}
noncomputable def t1 : RBox := {lo := 163643742167594467696855087402, hi := 163643742167794417355910966972}
noncomputable def t2 : RBox := {lo := 92782238220659555271129890405, hi := 92782238220835807117556203468}
noncomputable def t3 : RBox := {lo := -147479452025031036836384190134, hi := -147479452024905996244223358259}
noncomputable def t4 : RBox := {lo := -128045029463135168244522236271, hi := -128045029463060999766258224656}
noncomputable def t5 : RBox := {lo := 52901672261055195770100367801, hi := 52901672261092993360965922436}
noncomputable def t6 : RBox := {lo := 61818248685839728150464863822, hi := 61818248685856616868960918935}
noncomputable def t7 : RBox := {lo := -9292451948952619246443261204, hi := -9292451948945898673299074901}
noncomputable def t8 : RBox := {lo := -16495268084191663046481648242, hi := -16495268084189251625029472982}
noncomputable def t9 : RBox := {lo := 594537075625704089905694739, hi := 594537075626492161890257230}
noncomputable def t10 : RBox := {lo := 2839115048378496582542325352, hi := 2839115048378733132523427643}
noncomputable def t11 : RBox := {lo := 93850436036362335684848347, hi := 93850436036428029193217261}
noncomputable def t12 : RBox := {lo := -61839186594498546985068715579, hi := 61839186594498546985068715579}
noncomputable def t13 : RBox := {lo := -20500998507632111319484518539, hi := 20500998507632111319484518539}
noncomputable def t14 : RBox := {lo := -6523208948461922490851005092, hi := 6523208948461922490851005092}
noncomputable def t15 : RBox := {lo := -2001108592322595368095247195, hi := 2001108592322595368095247195}
noncomputable def t16 : RBox := {lo := -593882974596011604139733432, hi := 593882974596011604139733432}
noncomputable def t17 : RBox := {lo := -170914791314823074313359263, hi := 170914791314823074313359263}
noncomputable def t18 : RBox := {lo := -47763463222836881166984422, hi := 47763463222836881166984422}
noncomputable def t19 : RBox := {lo := -12968152058503371238596043, hi := 12968152058503371238596043}
noncomputable def t20 : RBox := {lo := -3420604834478252576726273, hi := 3420604834478252576726273}
noncomputable def t21 : RBox := {lo := -876206515302459865725797, hi := 876206515302459865725797}
noncomputable def t22 : RBox := {lo := -217861827796249410693090, hi := 217861827796249410693090}
noncomputable def t23 : RBox := {lo := -52558745128403565729773, hi := 52558745128403565729773}
noncomputable def t24 : RBox := {lo := -12299393946913104075874, hi := 12299393946913104075874}
noncomputable def t25 : RBox := {lo := -2791704545697118689729, hi := 2791704545697118689729}
noncomputable def t26 : RBox := {lo := -614700496900798892964, hi := 614700496900798892964}
noncomputable def t27 : RBox := {lo := -131343900200550587389, hi := 131343900200550587389}
noncomputable def t28 : RBox := {lo := -27247313584658673303, hi := 27247313584658673303}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 46127650728312799393830087411, hi := 46127650728454435494370449805}
noncomputable def t1 : RBox := {lo := 148429716731693475200093008701, hi := 148429716731857633132777811894}
noncomputable def t2 : RBox := {lo := 86055431382250791464584032005, hi := 86055431382395496639326915413}
noncomputable def t3 : RBox := {lo := -131232715979030111267158435668, hi := -131232715978927446603478288885}
noncomputable def t4 : RBox := {lo := -117143213135571484923620644179, hi := -117143213135510585577590236922}
noncomputable def t5 : RBox := {lo := 45224126096886651293158318446, hi := 45224126096917688485512964990}
noncomputable def t6 : RBox := {lo := 55973725023143821634074679589, hi := 55973725023157690552575167627}
noncomputable def t7 : RBox := {lo := -7106267733427155088812772709, hi := -7106267733421635789921980057}
noncomputable def t8 : RBox := {lo := -14748606002970944571372606034, hi := -14748606002968963998757626946}
noncomputable def t9 : RBox := {lo := 162403924362462454626460325, hi := 162403924363109803665507765}
noncomputable def t10 : RBox := {lo := 2496986637181665923419889481, hi := 2496986637181860272075753862}
noncomputable def t11 : RBox := {lo := 158096700721604579358317962, hi := 158096700721658572999621470}
noncomputable def t12 : RBox := {lo := -61839186594498546985068715579, hi := 61839186594498546985068715579}
noncomputable def t13 : RBox := {lo := -20500998507632111319484518539, hi := 20500998507632111319484518539}
noncomputable def t14 : RBox := {lo := -6523208948461922490851005092, hi := 6523208948461922490851005092}
noncomputable def t15 : RBox := {lo := -2001108592322595368095247195, hi := 2001108592322595368095247195}
noncomputable def t16 : RBox := {lo := -593882974596011604139733432, hi := 593882974596011604139733432}
noncomputable def t17 : RBox := {lo := -170914791314823074313359263, hi := 170914791314823074313359263}
noncomputable def t18 : RBox := {lo := -47763463222836881166984422, hi := 47763463222836881166984422}
noncomputable def t19 : RBox := {lo := -12968152058503371238596043, hi := 12968152058503371238596043}
noncomputable def t20 : RBox := {lo := -3420604834478252576726273, hi := 3420604834478252576726273}
noncomputable def t21 : RBox := {lo := -876206515302459865725797, hi := 876206515302459865725797}
noncomputable def t22 : RBox := {lo := -217861827796249410693090, hi := 217861827796249410693090}
noncomputable def t23 : RBox := {lo := -52558745128403565729773, hi := 52558745128403565729773}
noncomputable def t24 : RBox := {lo := -12299393946913104075874, hi := 12299393946913104075874}
noncomputable def t25 : RBox := {lo := -2791704545697118689729, hi := 2791704545697118689729}
noncomputable def t26 : RBox := {lo := -614700496900798892964, hi := 614700496900798892964}
noncomputable def t27 : RBox := {lo := -131343900200550587389, hi := 131343900200550587389}
noncomputable def t28 : RBox := {lo := -27247313584658673303, hi := 27247313584658673303}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 51063328972324674031030566552, hi := 51063328972497182379882261968}
noncomputable def t1 : RBox := {lo := -54547914055931472451970322324, hi := -54547914055864822565618362467}
noncomputable def t2 : RBox := {lo := 10309137580073283919014432267, hi := 10309137580092867457506244830}
noncomputable def t3 : RBox := {lo := 5462201926848370231267531787, hi := 5462201926853001364310525561}
noncomputable def t4 : RBox := {lo := -1580802832878211953636076991, hi := -1580802832877296293410595366}
noncomputable def t5 : RBox := {lo := -217702354983921783378460587, hi := -217702354983766237737038550}
noncomputable def t6 : RBox := {lo := 84798695042304153841515588, hi := 84798695042327320807902496}
noncomputable def t7 : RBox := {lo := 4248949222197484532829938, hi := 4248949222200557497230573}
noncomputable def t8 : RBox := {lo := -2514139320864451005407964, hi := -2514139320864083466701641}
noncomputable def t9 : RBox := {lo := -30205612743306008326488, hi := -30205612743265970121713}
noncomputable def t10 : RBox := {lo := 48080662642525641120803, hi := 48080662642529647115505}
noncomputable def t11 : RBox := {lo := -529788458378792918837, hi := -529788458378422077059}
noncomputable def t12 : RBox := {lo := -116361339442193107014831, hi := 116361339442193107014831}
noncomputable def t13 : RBox := {lo := -12858748514342521132471, hi := 12858748514342521132471}
noncomputable def t14 : RBox := {lo := -1363840942406677210505, hi := 1363840942406677210505}
noncomputable def t15 : RBox := {lo := -139460698457561636444, hi := 139460698457561636444}
noncomputable def t16 : RBox := {lo := -13796241869293868031, hi := 13796241869293868031}
noncomputable def t17 : RBox := {lo := -1323482852618229035, hi := 1323482852618229035}
noncomputable def t18 : RBox := {lo := -123285847235706941, hi := 123285847235706941}
noncomputable def t19 : RBox := {lo := -11157689062837503, hi := 11157689062837503}
noncomputable def t20 : RBox := {lo := -981019885685285, hi := 981019885685285}
noncomputable def t21 : RBox := {lo := -83764524801244, hi := 83764524801244}
noncomputable def t22 : RBox := {lo := -6942462444250, hi := 6942462444250}
noncomputable def t23 : RBox := {lo := -558285218147, hi := 558285218147}
noncomputable def t24 : RBox := {lo := -43548539931, hi := 43548539931}
noncomputable def t25 : RBox := {lo := -3294868496, hi := 3294868496}
noncomputable def t26 : RBox := {lo := -241830427, hi := 241830427}
noncomputable def t27 : RBox := {lo := -17224080, hi := 17224080}
noncomputable def t28 : RBox := {lo := -1191047, hi := 1191047}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 46127650728312799393830087411, hi := 46127650728454435494370449805}
noncomputable def t1 : RBox := {lo := -49476572243952544377592603965, hi := -49476572243897825066697669567}
noncomputable def t2 : RBox := {lo := 9561714598027865718287114667, hi := 9561714598043944071036323935}
noncomputable def t3 : RBox := {lo := 4860470962182498022351047736, hi := 4860470962186300417302164284}
noncomputable def t4 : RBox := {lo := -1446212507846561542266921534, hi := -1446212507845809698488768357}
noncomputable def t5 : RBox := {lo := -186107514802130405290176811, hi := -186107514802002680218758512}
noncomputable def t6 : RBox := {lo := 76781515806781648332064032, hi := 76781515806800672911625745}
noncomputable def t7 : RBox := {lo := 3249322237504177315922258, hi := 3249322237506701000828886}
noncomputable def t8 : RBox := {lo := -2247920439410294859224601, hi := -2247920439409992988684290}
noncomputable def t9 : RBox := {lo := -8250974158568805754484, hi := -8250974158535917016027}
noncomputable def t10 : RBox := {lo := 42286687957148570228452, hi := 42286687957151861540005}
noncomputable def t11 : RBox := {lo := -892460502981470603508, hi := -892460502981165807822}
noncomputable def t12 : RBox := {lo := -116361339442193107014831, hi := 116361339442193107014831}
noncomputable def t13 : RBox := {lo := -12858748514342521132471, hi := 12858748514342521132471}
noncomputable def t14 : RBox := {lo := -1363840942406677210505, hi := 1363840942406677210505}
noncomputable def t15 : RBox := {lo := -139460698457561636444, hi := 139460698457561636444}
noncomputable def t16 : RBox := {lo := -13796241869293868031, hi := 13796241869293868031}
noncomputable def t17 : RBox := {lo := -1323482852618229035, hi := 1323482852618229035}
noncomputable def t18 : RBox := {lo := -123285847235706941, hi := 123285847235706941}
noncomputable def t19 : RBox := {lo := -11157689062837503, hi := 11157689062837503}
noncomputable def t20 : RBox := {lo := -981019885685285, hi := 981019885685285}
noncomputable def t21 : RBox := {lo := -83764524801244, hi := 83764524801244}
noncomputable def t22 : RBox := {lo := -6942462444250, hi := 6942462444250}
noncomputable def t23 : RBox := {lo := -558285218147, hi := 558285218147}
noncomputable def t24 : RBox := {lo := -43548539931, hi := 43548539931}
noncomputable def t25 : RBox := {lo := -3294868496, hi := 3294868496}
noncomputable def t26 : RBox := {lo := -241830427, hi := 241830427}
noncomputable def t27 : RBox := {lo := -17224080, hi := 17224080}
noncomputable def t28 : RBox := {lo := -1191047, hi := 1191047}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein16

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein19
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 418041623508010471787007878659, hi := 418041623508182959018849675707}
noncomputable def t1 : RBox := {lo := -81811698922435974586121837941, hi := -81811698922302693741357525217}
noncomputable def t2 : RBox := {lo := -273168500513395047615580420033, hi := -273168500513316725173450600367}
noncomputable def t3 : RBox := {lo := 32043129629272688783760470984, hi := 32043129629309732203635744496}
noncomputable def t4 : RBox := {lo := 76307531174983436259852322340, hi := 76307531174998084572440023057}
noncomputable def t5 : RBox := {lo := -4523412912462351512597056177, hi := -4523412912457374834462057603}
noncomputable def t6 : RBox := {lo := -11987762926207518620806234059, hi := -11987762926206036181936169201}
noncomputable def t7 : RBox := {lo := 290474242025353641037453382, hi := 290474242025746905986865921}
noncomputable def t8 : RBox := {lo := 1218898688841931724200556925, hi := 1218898688842025791805309213}
noncomputable def t9 : RBox := {lo := -3623493619561941448330514, hi := -3623493619541448677210771}
noncomputable def t10 : RBox := {lo := -87438462752857870639303942, hi := -87438462752853770585710718}
noncomputable def t11 : RBox := {lo := -898889865421253576160071, hi := -898889865420494725080150}
noncomputable def t12 : RBox := {lo := -415519823301646288216618079, hi := 415519823301646288216618079}
noncomputable def t13 : RBox := {lo := -88441022552632104701542875, hi := 88441022552632104701542875}
noncomputable def t14 : RBox := {lo := -17961769109023805605644033, hi := 17961769109023805605644033}
noncomputable def t15 : RBox := {lo := -3499152986883578905581056, hi := 3499152986883578905581056}
noncomputable def t16 : RBox := {lo := -657025204371517831247787, hi := 657025204371517831247787}
noncomputable def t17 : RBox := {lo := -119404930671123464551117, hi := 119404930671123464551117}
noncomputable def t18 : RBox := {lo := -21074327843674396260647, hi := 21074327843674396260647}
noncomputable def t19 : RBox := {lo := -3621158106959460131472, hi := 3621158106959460131472}
noncomputable def t20 : RBox := {lo := -606685585115109330584, hi := 606685585115109330584}
noncomputable def t21 : RBox := {lo := -99171959366183814819, hi := 99171959366183814819}
noncomputable def t22 : RBox := {lo := -15816651699858251513, hi := 15816651699858251513}
noncomputable def t23 : RBox := {lo := -2460008358849052878, hi := 2460008358849052878}
noncomputable def t24 : RBox := {lo := -372867321116342342, hi := 372867321116342342}
noncomputable def t25 : RBox := {lo := -55036650600723914, hi := 55036650600723914}
noncomputable def t26 : RBox := {lo := -7905972890555824, hi := 7905972890555824}
noncomputable def t27 : RBox := {lo := -1104748937734647, hi := 1104748937734647}
noncomputable def t28 : RBox := {lo := -150128174659659, hi := 150128174659659}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 392499435998557686655700683177, hi := 392499435998699282161749424177}
noncomputable def t1 : RBox := {lo := -71453019841835113115440650969, hi := -71453019841725706234396581531}
noncomputable def t2 : RBox := {lo := -257655512395533580699579984749, hi := -257655512395469286066226511209}
noncomputable def t3 : RBox := {lo := 26565145161497646958012625271, hi := 26565145161528057177679541085}
noncomputable def t4 : RBox := {lo := 72159551303899914921530596953, hi := 72159551303911940833895360770}
noncomputable def t5 : RBox := {lo := -3254094907058880924229010317, hi := -3254094907054794980919407187}
noncomputable def t6 : RBox := {lo := -11347025459048271794830667738, hi := -11347025459047054622645133635}
noncomputable def t7 : RBox := {lo := 114373815928782454023583764, hi := 114373815929105365733717269}
noncomputable def t8 : RBox := {lo := 1154187779898513168042404589, hi := 1154187779898590411928929085}
noncomputable def t9 : RBox := {lo := 12983130781087111940810085, hi := 12983130781103940822387659}
noncomputable def t10 : RBox := {lo := -82839051474928266842125134, hi := -82839051474924899497510860}
noncomputable def t11 : RBox := {lo := -2039134302348838813220978, hi := -2039134302348215447477893}
noncomputable def t12 : RBox := {lo := -415519823301646288216618079, hi := 415519823301646288216618079}
noncomputable def t13 : RBox := {lo := -88441022552632104701542875, hi := 88441022552632104701542875}
noncomputable def t14 : RBox := {lo := -17961769109023805605644033, hi := 17961769109023805605644033}
noncomputable def t15 : RBox := {lo := -3499152986883578905581056, hi := 3499152986883578905581056}
noncomputable def t16 : RBox := {lo := -657025204371517831247787, hi := 657025204371517831247787}
noncomputable def t17 : RBox := {lo := -119404930671123464551117, hi := 119404930671123464551117}
noncomputable def t18 : RBox := {lo := -21074327843674396260647, hi := 21074327843674396260647}
noncomputable def t19 : RBox := {lo := -3621158106959460131472, hi := 3621158106959460131472}
noncomputable def t20 : RBox := {lo := -606685585115109330584, hi := 606685585115109330584}
noncomputable def t21 : RBox := {lo := -99171959366183814819, hi := 99171959366183814819}
noncomputable def t22 : RBox := {lo := -15816651699858251513, hi := 15816651699858251513}
noncomputable def t23 : RBox := {lo := -2460008358849052878, hi := 2460008358849052878}
noncomputable def t24 : RBox := {lo := -372867321116342342, hi := 372867321116342342}
noncomputable def t25 : RBox := {lo := -55036650600723914, hi := 55036650600723914}
noncomputable def t26 : RBox := {lo := -7905972890555824, hi := 7905972890555824}
noncomputable def t27 : RBox := {lo := -1104748937734647, hi := 1104748937734647}
noncomputable def t28 : RBox := {lo := -150128174659659, hi := 150128174659659}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 418041623508010471787007878659, hi := 418041623508182959018849675707}
noncomputable def t1 : RBox := {lo := 122717548383454040612036287825, hi := 122717548383653961879182756912}
noncomputable def t2 : RBox := {lo := -614629126155138857135055945075, hi := -614629126154962631640263850825}
noncomputable def t3 : RBox := {lo := -108145562498920346187270637674, hi := -108145562498795324645191589571}
noncomputable def t4 : RBox := {lo := 386306876573353646065502381846, hi := 386306876573427803147977616727}
noncomputable def t5 : RBox := {lo := 34349666803973190149196249922, hi := 34349666804010981798783895345}
noncomputable def t6 : RBox := {lo := -136548112081332516790121009829, hi := -136548112081315630884866677305}
noncomputable def t7 : RBox := {lo := -4963024744611785026509966948, hi := -4963024744605065726163363644}
noncomputable def t8 : RBox := {lo := 31239040224577789228436929628, hi := 31239040224580200078260288073}
noncomputable def t9 : RBox := {lo := 139299267409051434206132042, hi := 139299267409839245170877944}
noncomputable def t10 : RBox := {lo := -5042142370208500393926033664, hi := -5042142370208263964175422057}
noncomputable def t11 : RBox := {lo := 77751778803537294464733072, hi := 77751778803602933230482470}
noncomputable def t12 : RBox := {lo := -53912175394348194593781183722, hi := 53912175394348194593781183722}
noncomputable def t13 : RBox := {lo := -17212348193259286506845451795, hi := 17212348193259286506845451795}
noncomputable def t14 : RBox := {lo := -5243565968848784330677590020, hi := 5243565968848784330677590020}
noncomputable def t15 : RBox := {lo := -1532257714464254563700694382, hi := 1532257714464254563700694382}
noncomputable def t16 : RBox := {lo := -431560984230784735538460829, hi := 431560984230784735538460829}
noncomputable def t17 : RBox := {lo := -117645051650028866617248316, hi := 117645051650028866617248316}
noncomputable def t18 : RBox := {lo := -31145577997370339035337953, hi := 31145577997370339035337953}
noncomputable def t19 : RBox := {lo := -8027520243899622043481178, hi := 8027520243899622043481178}
noncomputable def t20 : RBox := {lo := -2017385324946328166284412, hi := 2017385324946328166284412}
noncomputable def t21 : RBox := {lo := -494658337976382597555488, hi := 494658337976382597555488}
noncomputable def t22 : RBox := {lo := -118337461902628652472489, hi := 118337461902628652472489}
noncomputable def t23 : RBox := {lo := -27608037810688158630507, hi := 27608037810688158630507}
noncomputable def t24 : RBox := {lo := -6276890317904993958782, hi := 6276890317904993958782}
noncomputable def t25 : RBox := {lo := -1389739726659286490149, hi := 1389739726659286490149}
noncomputable def t26 : RBox := {lo := -299452577981342345968, hi := 299452577981342345968}
noncomputable def t27 : RBox := {lo := -62766453036154687587, hi := 62766453036154687587}
noncomputable def t28 : RBox := {lo := -12794327338528462519, hi := 12794327338528462519}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 392499435998557686655700683177, hi := 392499435998699282161749424177}
noncomputable def t1 : RBox := {lo := 107179529762588559351594872296, hi := 107179529762752669673160976454}
noncomputable def t2 : RBox := {lo := -579724902889950556574054965686, hi := -579724902889805893649009650220}
noncomputable def t3 : RBox := {lo := -89657364920157192974668451162, hi := -89657364920054558483292610289}
noncomputable def t4 : RBox := {lo := 365307728475993319290248647074, hi := 365307728476054200471595263899}
noncomputable def t5 : RBox := {lo := 24710783200447349386356748326, hi := 24710783200478377018364047095}
noncomputable def t6 : RBox := {lo := -129249711869471720912993074704, hi := -129249711869457856561067225311}
noncomputable def t7 : RBox := {lo := -1954183870601198709840934901, hi := -1954183870595681460543575717}
noncomputable def t8 : RBox := {lo := 29580570405914628498149283236, hi := 29580570405916608174475405183}
noncomputable def t9 : RBox := {lo := -499115162430603256263781821, hi := -499115162429956297521415826}
noncomputable def t10 : RBox := {lo := -4776917139202186746836569373, hi := -4776917139201992568777850363}
noncomputable def t11 : RBox := {lo := 176380138797890293883967925, hi := 176380138797944213498855757}
noncomputable def t12 : RBox := {lo := -53912175394348194593781183722, hi := 53912175394348194593781183722}
noncomputable def t13 : RBox := {lo := -17212348193259286506845451795, hi := 17212348193259286506845451795}
noncomputable def t14 : RBox := {lo := -5243565968848784330677590020, hi := 5243565968848784330677590020}
noncomputable def t15 : RBox := {lo := -1532257714464254563700694382, hi := 1532257714464254563700694382}
noncomputable def t16 : RBox := {lo := -431560984230784735538460829, hi := 431560984230784735538460829}
noncomputable def t17 : RBox := {lo := -117645051650028866617248316, hi := 117645051650028866617248316}
noncomputable def t18 : RBox := {lo := -31145577997370339035337953, hi := 31145577997370339035337953}
noncomputable def t19 : RBox := {lo := -8027520243899622043481178, hi := 8027520243899622043481178}
noncomputable def t20 : RBox := {lo := -2017385324946328166284412, hi := 2017385324946328166284412}
noncomputable def t21 : RBox := {lo := -494658337976382597555488, hi := 494658337976382597555488}
noncomputable def t22 : RBox := {lo := -118337461902628652472489, hi := 118337461902628652472489}
noncomputable def t23 : RBox := {lo := -27608037810688158630507, hi := 27608037810688158630507}
noncomputable def t24 : RBox := {lo := -6276890317904993958782, hi := 6276890317904993958782}
noncomputable def t25 : RBox := {lo := -1389739726659286490149, hi := 1389739726659286490149}
noncomputable def t26 : RBox := {lo := -299452577981342345968, hi := 299452577981342345968}
noncomputable def t27 : RBox := {lo := -62766453036154687587, hi := 62766453036154687587}
noncomputable def t28 : RBox := {lo := -12794327338528462519, hi := 12794327338528462519}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein19

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein21
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 430171654644213129444216345717, hi := 430171654644385675173401219515}
noncomputable def t1 : RBox := {lo := 144713151994636564220186198622, hi := 144713151994836547621761922941}
noncomputable def t2 : RBox := {lo := -626788252601725972036647168129, hi := -626788252601549693503614460532}
noncomputable def t3 : RBox := {lo := -138581553449385425235477534260, hi := -138581553449260366245549865884}
noncomputable def t4 : RBox := {lo := 392038710732411125775427819029, hi := 392038710732485305251299013488}
noncomputable def t5 : RBox := {lo := 52566218610067641686413249387, hi := 52566218610105444927006290968}
noncomputable def t6 : RBox := {lo := -138349320301764257363240820348, hi := -138349320301747366180608240406}
noncomputable def t7 : RBox := {lo := -11182786194636026175789065420, hi := -11182786194629304732810142546}
noncomputable def t8 : RBox := {lo := 31615755973534949301186928047, hi := 31615755973537360933507239777}
noncomputable def t9 : RBox := {lo := 1514999433976339067254918735, hi := 1514999433977127136680470446}
noncomputable def tr10 : RBox := {lo := -371133651526043528725074012, hi := 371133651526043528725074012}
noncomputable def t10 : RBox := {lo := -26063889024553967598026327108, hi := 16738984000761394528842340517}
noncomputable def tr11 : RBox := {lo := -118092620930630225462300918, hi := 118092620930630225462300918}
noncomputable def t11 : RBox := {lo := -10334915409011369615460661094, hi := 10094531387862087184931194888}
noncomputable def t12 : RBox := {lo := -51162317996940730898206516312, hi := 51162317996940730898206516312}
noncomputable def t13 : RBox := {lo := -16073196934339071663200440071, hi := 16073196934339071663200440071}
noncomputable def t14 : RBox := {lo := -4801042232493527104590166183, hi := 4801042232493527104590166183}
noncomputable def t15 : RBox := {lo := -1370423344206941770097461362, hi := 1370423344206941770097461362}
noncomputable def t16 : RBox := {lo := -375651332374229463579451301, hi := 375651332374229463579451301}
noncomputable def t17 : RBox := {lo := -99341861518469404294500801, hi := 99341861518469404294500801}
noncomputable def t18 : RBox := {lo := -25451841483023795969396598, hi := 25451841483023795969396598}
noncomputable def t19 : RBox := {lo := -6340229876241134019004759, hi := 6340229876241134019004759}
noncomputable def t20 : RBox := {lo := -1539969542447927337362309, hi := 1539969542447927337362309}
noncomputable def t21 : RBox := {lo := -365409763453884912068065, hi := 365409763453884912068065}
noncomputable def t22 : RBox := {lo := -84793777425826568097104, hi := 84793777425826568097104}
noncomputable def t23 : RBox := {lo := -19247738723856548849879, hi := 19247738723856548849879}
noncomputable def t24 : RBox := {lo := -4272541658258472116877, hi := 4272541658258472116877}
noncomputable def t25 : RBox := {lo := -926793089502574754670, hi := 926793089502574754670}
noncomputable def t26 : RBox := {lo := -196290930856939223080, hi := 196290930856939223080}
noncomputable def t27 : RBox := {lo := -40557817829263615547, hi := 40557817829263615547}
noncomputable def t28 : RBox := {lo := -8169491131565603124, hi := 8169491131565603124}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 414179948148527064521911957537, hi := 414179948148668674334322134540}
noncomputable def t1 : RBox := {lo := 146419130032788328238769469414, hi := 146419130032952454330239278980}
noncomputable def t2 : RBox := {lo := -601594943171383577704221420370, hi := -601594943171238900925176563480}
noncomputable def t3 : RBox := {lo := -143910907196715460737904317786, hi := -143910907196612816250310010827}
noncomputable def t4 : RBox := {lo := 375909965297851310269174392328, hi := 375909965297912197540545613024}
noncomputable def t5 : RBox := {lo := 57214968475016064557066727826, hi := 57214968475047095376848915822}
noncomputable def t6 : RBox := {lo := -132804853513438302353063095082, hi := -132804853513424436541098221230}
noncomputable def t7 : RBox := {lo := -13095624130129339578994148388, hi := -13095624130123821741441594358}
noncomputable def t8 : RBox := {lo := 30423850556686034879047024055, hi := 30423850556688014765140824165}
noncomputable def t9 : RBox := {lo := 1987102568526522326247618241, hi := 1987102568527169350064202610}
noncomputable def tr10 : RBox := {lo := -371133651526043528725074012, hi := 371133651526043528725074012}
noncomputable def t10 : RBox := {lo := -25897090971808994131515506437, hi := 16905782053506325654008060165}
noncomputable def tr11 : RBox := {lo := -118092620930630225462300918, hi := 118092620930630225462300918}
noncomputable def t11 : RBox := {lo := -10394135058019566630244128111, hi := 10035311738853878421022840857}
noncomputable def t12 : RBox := {lo := -51162317996940730898206516312, hi := 51162317996940730898206516312}
noncomputable def t13 : RBox := {lo := -16073196934339071663200440071, hi := 16073196934339071663200440071}
noncomputable def t14 : RBox := {lo := -4801042232493527104590166183, hi := 4801042232493527104590166183}
noncomputable def t15 : RBox := {lo := -1370423344206941770097461362, hi := 1370423344206941770097461362}
noncomputable def t16 : RBox := {lo := -375651332374229463579451301, hi := 375651332374229463579451301}
noncomputable def t17 : RBox := {lo := -99341861518469404294500801, hi := 99341861518469404294500801}
noncomputable def t18 : RBox := {lo := -25451841483023795969396598, hi := 25451841483023795969396598}
noncomputable def t19 : RBox := {lo := -6340229876241134019004759, hi := 6340229876241134019004759}
noncomputable def t20 : RBox := {lo := -1539969542447927337362309, hi := 1539969542447927337362309}
noncomputable def t21 : RBox := {lo := -365409763453884912068065, hi := 365409763453884912068065}
noncomputable def t22 : RBox := {lo := -84793777425826568097104, hi := 84793777425826568097104}
noncomputable def t23 : RBox := {lo := -19247738723856548849879, hi := 19247738723856548849879}
noncomputable def t24 : RBox := {lo := -4272541658258472116877, hi := 4272541658258472116877}
noncomputable def t25 : RBox := {lo := -926793089502574754670, hi := 926793089502574754670}
noncomputable def t26 : RBox := {lo := -196290930856939223080, hi := 196290930856939223080}
noncomputable def t27 : RBox := {lo := -40557817829263615547, hi := 40557817829263615547}
noncomputable def t28 : RBox := {lo := -8169491131565603124, hi := 8169491131565603124}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 430171654644213129444216345717, hi := 430171654644385675173401219515}
noncomputable def t1 : RBox := {lo := -96475434663224365081174615294, hi := -96475434663091042813457465748}
noncomputable def t2 : RBox := {lo := -278572556711878209794065408057, hi := -278572556711799863779384204681}
noncomputable def t3 : RBox := {lo := 41061201022003071480162923225, hi := 41061201022040125995697047188}
noncomputable def t4 : RBox := {lo := 77439745329858987807491914870, hi := 77439745329873640543466471800}
noncomputable def t5 : RBox := {lo := -6922300393100305504790951897, hi := -6922300393095327300268411442}
noncomputable def t6 : RBox := {lo := -12145893689043775680723473940, hi := -12145893689042292778544482011}
noncomputable def t7 : RBox := {lo := 654502347010768635482258000, hi := 654502347011162025834933870}
noncomputable def t8 : RBox := {lo := 1233597550560119954443507633, hi := 1233597550560214052580072151}
noncomputable def t9 : RBox := {lo := -39408612010175740180887104, hi := -39408612010155240686608667}
noncomputable def tr10 : RBox := {lo := -371133651526043528725074012, hi := 371133651526043528725074012}
noncomputable def t10 : RBox := {lo := -451987711242243946897982336, hi := 290279591809847211596039843}
noncomputable def tr11 : RBox := {lo := -118092620930630225462300918, hi := 118092620930630225462300918}
noncomputable def t11 : RBox := {lo := -116703078699281131234167596, hi := 119482163161980078536263295}
noncomputable def t12 : RBox := {lo := -394325719158795113209281728, hi := 394325719158795113209281728}
noncomputable def t13 : RBox := {lo := -82587800142195574588673691, hi := 82587800142195574588673691}
noncomputable def t14 : RBox := {lo := -16445909630017244117953782, hi := 16445909630017244117953782}
noncomputable def t15 : RBox := {lo := -3129578590409225449893404, hi := 3129578590409225449893404}
noncomputable def t16 : RBox := {lo := -571906178834794457983058, hi := 571906178834794457983058}
noncomputable def t17 : RBox := {lo := -100827938965423342075918, hi := 100827938965423342075918}
noncomputable def t18 : RBox := {lo := -17221720903165216877834, hi := 17221720903165216877834}
noncomputable def t19 : RBox := {lo := -2860033250465415001628, hi := 2860033250465415001628}
noncomputable def t20 : RBox := {lo := -463112976666628679145, hi := 463112976666628679145}
noncomputable def t21 : RBox := {lo := -73259458966171742099, hi := 73259458966171742099}
noncomputable def t22 : RBox := {lo := -11333297353995478269, hi := 11333297353995478269}
noncomputable def t23 : RBox := {lo := -1715065680303394038, hi := 1715065680303394038}
noncomputable def t24 : RBox := {lo := -253802612725042730, hi := 253802612725042730}
noncomputable def t25 : RBox := {lo := -36702978599261021, hi := 36702978599261021}
noncomputable def t26 : RBox := {lo := -5182359051567824, hi := 5182359051567824}
noncomputable def t27 : RBox := {lo := -713855953241536, hi := 713855953241536}
noncomputable def t28 : RBox := {lo := -95860513728366, hi := 95860513728366}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 414179948148527064521911957537, hi := 414179948148668674334322134540}
noncomputable def t1 : RBox := {lo := -97612753355301636220159519320, hi := -97612753355192218825846312943}
noncomputable def t2 : RBox := {lo := -267375530298392701201876186831, hi := -267375530298328400411189583769}
noncomputable def t3 : RBox := {lo := 42640268798996390000091855060, hi := 42640268799026803181601279344}
noncomputable def t4 : RBox := {lo := 74253820305748406966750497250, hi := 74253820305760434082083084054}
noncomputable def t5 : RBox := {lo := -7534481445273691572259939532, hi := -7534481445269605209161050578}
noncomputable def t6 : RBox := {lo := -11659136659615982648279887634, hi := -11659136659614765347915344525}
noncomputable def t7 : RBox := {lo := 766456281964265744355063593, hi := 766456281964588690494399174}
noncomputable def t8 : RBox := {lo := 1187091257813081074384398439, hi := 1187091257813158326455730984}
noncomputable def t9 : RBox := {lo := -51689097956912600072797426, hi := -51689097956895769498490095}
noncomputable def tr10 : RBox := {lo := -371133651526043528725074012, hi := 371133651526043528725074012}
noncomputable def t10 : RBox := {lo := -449095177820664363336752165, hi := 293172125231426060893567268}
noncomputable def tr11 : RBox := {lo := -118092620930630225462300918, hi := 118092620930630225462300918}
noncomputable def t11 : RBox := {lo := -116018439156027158271123858, hi := 120166802705233915667439891}
noncomputable def t12 : RBox := {lo := -394325719158795113209281728, hi := 394325719158795113209281728}
noncomputable def t13 : RBox := {lo := -82587800142195574588673691, hi := 82587800142195574588673691}
noncomputable def t14 : RBox := {lo := -16445909630017244117953782, hi := 16445909630017244117953782}
noncomputable def t15 : RBox := {lo := -3129578590409225449893404, hi := 3129578590409225449893404}
noncomputable def t16 : RBox := {lo := -571906178834794457983058, hi := 571906178834794457983058}
noncomputable def t17 : RBox := {lo := -100827938965423342075918, hi := 100827938965423342075918}
noncomputable def t18 : RBox := {lo := -17221720903165216877834, hi := 17221720903165216877834}
noncomputable def t19 : RBox := {lo := -2860033250465415001628, hi := 2860033250465415001628}
noncomputable def t20 : RBox := {lo := -463112976666628679145, hi := 463112976666628679145}
noncomputable def t21 : RBox := {lo := -73259458966171742099, hi := 73259458966171742099}
noncomputable def t22 : RBox := {lo := -11333297353995478269, hi := 11333297353995478269}
noncomputable def t23 : RBox := {lo := -1715065680303394038, hi := 1715065680303394038}
noncomputable def t24 : RBox := {lo := -253802612725042730, hi := 253802612725042730}
noncomputable def t25 : RBox := {lo := -36702978599261021, hi := 36702978599261021}
noncomputable def t26 : RBox := {lo := -5182359051567824, hi := 5182359051567824}
noncomputable def t27 : RBox := {lo := -713855953241536, hi := 713855953241536}
noncomputable def t28 : RBox := {lo := -95860513728366, hi := 95860513728366}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein21

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein24
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein24
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 56184223714027815290723755404, hi := 56184223714200634473775091433}
noncomputable def t1 : RBox := {lo := -59868745884035434218966874355, hi := -59868745883968673676876534670}
noncomputable def t2 : RBox := {lo := 11031000183303260760566174535, hi := 11031000183322875720102892426}
noncomputable def t3 : RBox := {lo := 6187511833106429069719787220, hi := 6187511833111067549927752152}
noncomputable def t4 : RBox := {lo := -1737659287071442056634042277, hi := -1737659287070524943549657359}
noncomputable def t5 : RBox := {lo := -263473699464644947859604727, hi := -263473699464489154079855935}
noncomputable def t6 : RBox := {lo := 95616783629652836183313307, hi := 95616783629676040341774047}
noncomputable def t7 : RBox := {lo := 6071265818763913287893261, hi := 6071265818766991194890756}
noncomputable def t8 : RBox := {lo := -2926726183987974246652059, hi := -2926726183987606123156233}
noncomputable def t9 : RBox := {lo := -82271876530885740039855, hi := -82271876530845640563759}
noncomputable def tr10 : RBox := {lo := -185486386187469648751994235, hi := 185486386187469648751994235}
noncomputable def t10 : RBox := {lo := -124086872703215010463964, hi := 238191225319190658504733}
noncomputable def tr11 : RBox := {lo := -58997102609725292366925614, hi := 58997102609725292366925614}
noncomputable def t11 : RBox := {lo := -27650510125182466740477, hi := 29963847892127760219069}
noncomputable def t12 : RBox := {lo := -92005094558355516319346, hi := 92005094558355516319346}
noncomputable def t13 : RBox := {lo := -9492764401100362812387, hi := 9492764401100362812387}
noncomputable def t14 : RBox := {lo := -927581682407947607361, hi := 927581682407947607361}
noncomputable def t15 : RBox := {lo := -86223802489917842930, hi := 86223802489917842930}
noncomputable def t16 : RBox := {lo := -7658197989607200361, hi := 7658197989607200361}
noncomputable def t17 : RBox := {lo := -652747664927167744, hi := 652747664927167744}
noncomputable def t18 : RBox := {lo := -53623681422163501, hi := 53623681422163501}
noncomputable def t19 : RBox := {lo := -4263623176223224, hi := 4263623176223224}
noncomputable def t20 : RBox := {lo := -329394523921959, hi := 329394523921959}
noncomputable def t21 : RBox := {lo := -24813157369210, hi := 24813157369210}
noncomputable def t22 : RBox := {lo := -1827741453474, hi := 1827741453474}
noncomputable def t23 : RBox := {lo := -131921188015, hi := 131921188015}
noncomputable def t24 : RBox := {lo := -9341435340, hi := 9341435340}
noncomputable def t25 : RBox := {lo := -649223786, hi := 649223786}
noncomputable def t26 : RBox := {lo := -44274198, hi := 44274198}
noncomputable def t27 : RBox := {lo := -2960569, hi := 2960569}
noncomputable def t28 : RBox := {lo := -193934, hi := 193934}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 55707558187076143185639554670, hi := 55707558187217860403941610293}
noncomputable def t1 : RBox := {lo := -59128602531392021613379739619, hi := -59128602531337272160459467172}
noncomputable def t2 : RBox := {lo := 10684431994838973414905762527, hi := 10684431994855060487034403663}
noncomputable def t3 : RBox := {lo := 6186589610185928988767128154, hi := 6186589610189733436996142539}
noncomputable def t4 : RBox := {lo := -1698518011926227031510010436, hi := -1698518011925474782452765191}
noncomputable def t5 : RBox := {lo := -269012808335484253185851566, hi := -269012808335356459724083924}
noncomputable def t6 : RBox := {lo := 93896449598905752814327072, hi := 93896449598924787333920047}
noncomputable def t7 : RBox := {lo := 6438326101583658030761871, hi := 6438326101586182952570596}
noncomputable def t8 : RBox := {lo := -2886556070332220908785551, hi := -2886556070331918911728886}
noncomputable def t9 : RBox := {lo := -94132080047305870085061, hi := -94132080047272972228660}
noncomputable def tr10 : RBox := {lo := -185486386187469648751994235, hi := 185486386187469648751994235}
noncomputable def t10 : RBox := {lo := -125023940880328252207948, hi := 237254157142076695970327}
noncomputable def tr11 : RBox := {lo := -58997102609725292366925614, hi := 58997102609725292366925614}
noncomputable def t11 : RBox := {lo := -27442525004042190656057, hi := 30171833013267969621905}
noncomputable def t12 : RBox := {lo := -92005094558355516319346, hi := 92005094558355516319346}
noncomputable def t13 : RBox := {lo := -9492764401100362812387, hi := 9492764401100362812387}
noncomputable def t14 : RBox := {lo := -927581682407947607361, hi := 927581682407947607361}
noncomputable def t15 : RBox := {lo := -86223802489917842930, hi := 86223802489917842930}
noncomputable def t16 : RBox := {lo := -7658197989607200361, hi := 7658197989607200361}
noncomputable def t17 : RBox := {lo := -652747664927167744, hi := 652747664927167744}
noncomputable def t18 : RBox := {lo := -53623681422163501, hi := 53623681422163501}
noncomputable def t19 : RBox := {lo := -4263623176223224, hi := 4263623176223224}
noncomputable def t20 : RBox := {lo := -329394523921959, hi := 329394523921959}
noncomputable def t21 : RBox := {lo := -24813157369210, hi := 24813157369210}
noncomputable def t22 : RBox := {lo := -1827741453474, hi := 1827741453474}
noncomputable def t23 : RBox := {lo := -131921188015, hi := 131921188015}
noncomputable def t24 : RBox := {lo := -9341435340, hi := 9341435340}
noncomputable def t25 : RBox := {lo := -649223786, hi := 649223786}
noncomputable def t26 : RBox := {lo := -44274198, hi := 44274198}
noncomputable def t27 : RBox := {lo := -2960569, hi := 2960569}
noncomputable def t28 : RBox := {lo := -193934, hi := 193934}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 56184223714027815290723755404, hi := 56184223714200634473775091433}
noncomputable def t1 : RBox := {lo := 179606237651906021030629604011, hi := 179606237652106302656900623064}
noncomputable def t2 : RBox := {lo := 99279001649729346845095570819, hi := 99279001649905881480926031828}
noncomputable def t3 : RBox := {lo := -167062819493998823848049308088, hi := -167062819493873584882434254960}
noncomputable def t4 : RBox := {lo := -140750402252786806587357424407, hi := -140750402252712520427522246094}
noncomputable def t5 : RBox := {lo := 64024108969870864441404992205, hi := 64024108969908722329883948661}
noncomputable def t6 : RBox := {lo := 69704635266016917577635401372, hi := 69704635266033833409153279705}
noncomputable def t7 : RBox := {lo := -13277858345643409743226081254, hi := -13277858345636678360622563327}
noncomputable def t8 : RBox := {lo := -19202250493145099032284153205, hi := -19202250493142683774028046122}
noncomputable def t9 : RBox := {lo := 1619357345756634743216474355, hi := 1619357345757424021204447705}
noncomputable def tr10 : RBox := {lo := -185486386187469648751994235, hi := 185486386187469648751994235}
noncomputable def t10 : RBox := {lo := -7327205746252143152886601356, hi := 14064953663872889194045939648}
noncomputable def tr11 : RBox := {lo := -58997102609725292366925614, hi := 58997102609725292366925614}
noncomputable def t11 : RBox := {lo := -5308005762546756339527350146, hi := 4898204917145698435675215457}
noncomputable def t12 : RBox := {lo := -48895279457187013948269047943, hi := 48895279457187013948269047943}
noncomputable def t13 : RBox := {lo := -15134532618255533740132000351, hi := 15134532618255533740132000351}
noncomputable def t14 : RBox := {lo := -4436594431925058759630009084, hi := 4436594431925058759630009084}
noncomputable def t15 : RBox := {lo := -1237217323114199565829174978, hi := 1237217323114199565829174978}
noncomputable def t16 : RBox := {lo := -329660312221382053495992951, hi := 329660312221382053495992951}
noncomputable def t17 : RBox := {lo := -84295939846563825576348090, hi := 84295939846563825576348090}
noncomputable def t18 : RBox := {lo := -20774912878554798685150661, hi := 20774912878554798685150661}
noncomputable def t19 : RBox := {lo := -4955444927532403499927245, hi := 4955444927532403499927245}
noncomputable def t20 : RBox := {lo := -1148527687785906431688423, hi := 1148527687785906431688423}
noncomputable def t21 : RBox := {lo := -259554390163556698989919, hi := 259554390163556698989919}
noncomputable def t22 : RBox := {lo := -57356463501299681808300, hi := 57356463501299681808300}
noncomputable def t23 : RBox := {lo := -12419479994321041648233, hi := 12419479994321041648233}
noncomputable def t24 : RBox := {lo := -2638297253070937662254, hi := 2638297253070937662254}
noncomputable def t25 : RBox := {lo := -550079918257030980703, hi := 550079918257030980703}
noncomputable def t26 : RBox := {lo := -112539070762571183662, hi := 112539070762571183662}
noncomputable def t27 : RBox := {lo := -22576099940430149943, hi := 22576099940430149943}
noncomputable def t28 : RBox := {lo := -4436570569074936528, hi := 4436570569074936528}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 55707558187076143185639554670, hi := 55707558187217860403941610293}
noncomputable def t1 : RBox := {lo := 177385807594011816481378401517, hi := 177385807594176064840139218856}
noncomputable def t2 : RBox := {lo := 96159887953550760734151862745, hi := 96159887953695544383309632961}
noncomputable def t3 : RBox := {lo := -167037919475122802798895848547, hi := -167037919475020082696712460174}
noncomputable def t4 : RBox := {lo := -137579958966024389552310845286, hi := -137579958965963457378673980546}
noncomputable def t5 : RBox := {lo := 65370112425491619712952393547, hi := 65370112425522673524161930341}
noncomputable def t6 : RBox := {lo := 68450511757602293801644435875, hi := 68450511757616169966427713728}
noncomputable def t7 : RBox := {lo := -14080619184168982117271891641, hi := -14080619184163460113276212645}
noncomputable def t8 : RBox := {lo := -18938694377449701382541995037, hi := -18938694377447719979853222199}
noncomputable def t9 : RBox := {lo := 1852801731570473912376719931, hi := 1852801731571121440884244015}
noncomputable def tr10 : RBox := {lo := -185486386187469648751994235, hi := 185486386187469648751994235}
noncomputable def t10 : RBox := {lo := -7382538685042502964627119780, hi := 14009620725082486820351820167}
noncomputable def tr11 : RBox := {lo := -58997102609725292366925614, hi := 58997102609725292366925614}
noncomputable def t11 : RBox := {lo := -5344849702801381014611530388, hi := 4861360976891061948148389426}
noncomputable def t12 : RBox := {lo := -48895279457187013948269047943, hi := 48895279457187013948269047943}
noncomputable def t13 : RBox := {lo := -15134532618255533740132000351, hi := 15134532618255533740132000351}
noncomputable def t14 : RBox := {lo := -4436594431925058759630009084, hi := 4436594431925058759630009084}
noncomputable def t15 : RBox := {lo := -1237217323114199565829174978, hi := 1237217323114199565829174978}
noncomputable def t16 : RBox := {lo := -329660312221382053495992951, hi := 329660312221382053495992951}
noncomputable def t17 : RBox := {lo := -84295939846563825576348090, hi := 84295939846563825576348090}
noncomputable def t18 : RBox := {lo := -20774912878554798685150661, hi := 20774912878554798685150661}
noncomputable def t19 : RBox := {lo := -4955444927532403499927245, hi := 4955444927532403499927245}
noncomputable def t20 : RBox := {lo := -1148527687785906431688423, hi := 1148527687785906431688423}
noncomputable def t21 : RBox := {lo := -259554390163556698989919, hi := 259554390163556698989919}
noncomputable def t22 : RBox := {lo := -57356463501299681808300, hi := 57356463501299681808300}
noncomputable def t23 : RBox := {lo := -12419479994321041648233, hi := 12419479994321041648233}
noncomputable def t24 : RBox := {lo := -2638297253070937662254, hi := 2638297253070937662254}
noncomputable def t25 : RBox := {lo := -550079918257030980703, hi := 550079918257030980703}
noncomputable def t26 : RBox := {lo := -112539070762571183662, hi := 112539070762571183662}
noncomputable def t27 : RBox := {lo := -22576099940430149943, hi := 22576099940430149943}
noncomputable def t28 : RBox := {lo := -4436570569074936528, hi := 4436570569074936528}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein24

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein25
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein25
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 29655977112444124283700827689, hi := 29655977112617091880525618752}
noncomputable def t1 : RBox := {lo := 24052765476858387398727985203, hi := 24052765476992015827436991939}
noncomputable def t2 : RBox := {lo := -38183550462389263217353379800, hi := -38183550462310742101608049055}
noncomputable def t3 : RBox := {lo := -19362943412857082348347183575, hi := -19362943412819945837649640479}
noncomputable def t4 : RBox := {lo := 21171041745851008316290120569, hi := 21171041745865693462806059000}
noncomputable def t5 : RBox := {lo := 3965327252413217832059442043, hi := 3965327252418207112829606790}
noncomputable def t6 : RBox := {lo := -4935150960199374917168861381, hi := -4935150960197888679457895399}
noncomputable def t7 : RBox := {lo := -378844461502999264828875486, hi := -378844461502604976050347415}
noncomputable def tr8 : RBox := {lo := -1142567497394338112201783090, hi := 1142567497394338112201783090}
noncomputable def t8 : RBox := {lo := -503864974496040793348982304, hi := 1781270020292729747064924144}
noncomputable def tr9 : RBox := {lo := -429035170759864269207836261, hi := 429035170759864269207836261}
noncomputable def t9 : RBox := {lo := -398518728801133769593338404, hi := 459551612718615316606923582}
noncomputable def tr10 : RBox := {lo := -147751113260532258274768477, hi := 147751113260532258274768477}
noncomputable def t10 : RBox := {lo := -200767112318810163341042426, hi := 94735114202258464323806212}
noncomputable def t11 : RBox := {lo := -1709635599354057588977945053, hi := 1709635599354057588977945053}
noncomputable def t12 : RBox := {lo := -373303454578363789549965966, hi := 373303454578363789549965966}
noncomputable def t13 : RBox := {lo := -76785249843842576607819054, hi := 76785249843842576607819054}
noncomputable def t14 : RBox := {lo := -14944038864773772626460091, hi := 14944038864773772626460091}
noncomputable def t15 : RBox := {lo := -2763638568673854239576766, hi := 2763638568673854239576766}
noncomputable def t16 : RBox := {lo := -487679883890270618281306, hi := 487679883890270618281306}
noncomputable def t17 : RBox := {lo := -82459113489707738598146, hi := 82459113489707738598146}
noncomputable def t18 : RBox := {lo := -13415358447817719868817, hi := 13415358447817719868817}
noncomputable def t19 : RBox := {lo := -2108727150330305406116, hi := 2108727150330305406116}
noncomputable def t20 : RBox := {lo := -321538539951788029867, hi := 321538539951788029867}
noncomputable def t21 : RBox := {lo := -47737694023601780598, hi := 47737694023601780598}
noncomputable def t22 : RBox := {lo := -6923525363928755660, hi := 6923525363928755660}
noncomputable def t23 : RBox := {lo := -983493777958713191, hi := 983493777958713191}
noncomputable def t24 : RBox := {lo := -137086330848278101, hi := 137086330848278101}
noncomputable def t25 : RBox := {lo := -18768592723534679, hi := 18768592723534679}
noncomputable def t26 : RBox := {lo := -2524547656204976, hi := 2524547656204976}
noncomputable def t27 : RBox := {lo := -333485942635723, hi := 333485942635723}
noncomputable def t28 : RBox := {lo := -43227396073138, hi := 43227396073138}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 29638183521361191053993960230, hi := 29638183521502957680243285541}
noncomputable def t1 : RBox := {lo := 24261152379661021849680624064, hi := 24261152379770558305534220332}
noncomputable def t2 : RBox := {lo := -37990553124485490674124929406, hi := -37990553124421120526813504660}
noncomputable def t3 : RBox := {lo := -19646468994740787714457424895, hi := -19646468994710341817009928549}
noncomputable def t4 : RBox := {lo := 21026861620643615506068559885, hi := 21026861620655655587008236366}
noncomputable def t5 : RBox := {lo := 4128498544941416258465355730, hi := 4128498544945507057100507137}
noncomputable def t6 : RBox := {lo := -4910245760980149188392355564, hi := -4910245760978930551804536380}
noncomputable def t7 : RBox := {lo := -416871061591267258873337488, hi := -416871061590943952547896317}
noncomputable def tr8 : RBox := {lo := -1142567497394338112201783090, hi := 1142567497394338112201783090}
noncomputable def t8 : RBox := {lo := -509332298757771549635289121, hi := 1775802696030982007558737419}
noncomputable def tr9 : RBox := {lo := -429035170759864269207836261, hi := 429035170759864269207836261}
noncomputable def t9 : RBox := {lo := -393965622491575124144032021, hi := 464104719028170261934683912}
noncomputable def tr10 : RBox := {lo := -147751113260532258274768477, hi := 147751113260532258274768477}
noncomputable def t10 : RBox := {lo := -200430389231047175666789199, hi := 95071837290020711647146340}
noncomputable def t11 : RBox := {lo := -1709635599354057588977945053, hi := 1709635599354057588977945053}
noncomputable def t12 : RBox := {lo := -373303454578363789549965966, hi := 373303454578363789549965966}
noncomputable def t13 : RBox := {lo := -76785249843842576607819054, hi := 76785249843842576607819054}
noncomputable def t14 : RBox := {lo := -14944038864773772626460091, hi := 14944038864773772626460091}
noncomputable def t15 : RBox := {lo := -2763638568673854239576766, hi := 2763638568673854239576766}
noncomputable def t16 : RBox := {lo := -487679883890270618281306, hi := 487679883890270618281306}
noncomputable def t17 : RBox := {lo := -82459113489707738598146, hi := 82459113489707738598146}
noncomputable def t18 : RBox := {lo := -13415358447817719868817, hi := 13415358447817719868817}
noncomputable def t19 : RBox := {lo := -2108727150330305406116, hi := 2108727150330305406116}
noncomputable def t20 : RBox := {lo := -321538539951788029867, hi := 321538539951788029867}
noncomputable def t21 : RBox := {lo := -47737694023601780598, hi := 47737694023601780598}
noncomputable def t22 : RBox := {lo := -6923525363928755660, hi := 6923525363928755660}
noncomputable def t23 : RBox := {lo := -983493777958713191, hi := 983493777958713191}
noncomputable def t24 : RBox := {lo := -137086330848278101, hi := 137086330848278101}
noncomputable def t25 : RBox := {lo := -18768592723534679, hi := 18768592723534679}
noncomputable def t26 : RBox := {lo := -2524547656204976, hi := 2524547656204976}
noncomputable def t27 : RBox := {lo := -333485942635723, hi := 333485942635723}
noncomputable def t28 : RBox := {lo := -43227396073138, hi := 43227396073138}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 29655977112444124283700827689, hi := 29655977112617091880525618752}
noncomputable def t1 : RBox := {lo := -12026382738496007913718495970, hi := -12026382738429193699363992601}
noncomputable def t2 : RBox := {lo := -9545887615597315804338344950, hi := -9545887615577685525402012263}
noncomputable def t3 : RBox := {lo := 2420367926602493229706205059, hi := 2420367926607135293543397947}
noncomputable def t4 : RBox := {lo := 1323190109115688019768132535, hi := 1323190109116605841425378688}
noncomputable def t5 : RBox := {lo := -123916476638068972275925213, hi := -123916476637913057251857563}
noncomputable def t6 : RBox := {lo := -77111733753115233080763460, hi := -77111733753092010616529615}
noncomputable def t7 : RBox := {lo := 2959722355489101375393339, hi := 2959722355492181756475590}
noncomputable def tr8 : RBox := {lo := -1142567497394338112201783090, hi := 1142567497394338112201783090}
noncomputable def t8 : RBox := {lo := -1968222556625159349019463, hi := 6958086016768475574472360}
noncomputable def tr9 : RBox := {lo := -429035170759864269207836261, hi := 429035170759864269207836261}
noncomputable def t9 : RBox := {lo := -897561743591045540247898, hi := 778356892189714393736990}
noncomputable def tr10 : RBox := {lo := -147751113260532258274768477, hi := 147751113260532258274768477}
noncomputable def t10 : RBox := {lo := -196061633123838050137737, hi := 92514759963143031566218}
noncomputable def t11 : RBox := {lo := -834783007497098432118138, hi := 834783007497098432118138}
noncomputable def t12 : RBox := {lo := -91138538715420847058098, hi := 91138538715420847058098}
noncomputable def t13 : RBox := {lo := -9373199443828439527322, hi := 9373199443828439527322}
noncomputable def t14 : RBox := {lo := -912111747117539833158, hi := 912111747117539833158}
noncomputable def t15 : RBox := {lo := -84339555928767524402, hi := 84339555928767524402}
noncomputable def t16 : RBox := {lo := -7441404478306131261, hi := 7441404478306131261}
noncomputable def t17 : RBox := {lo := -629113109510099325, hi := 629113109510099325}
noncomputable def t18 : RBox := {lo := -51175531188269501, hi := 51175531188269501}
noncomputable def t19 : RBox := {lo := -4022077847157108, hi := 4022077847157108}
noncomputable def t20 : RBox := {lo := -306643047286786, hi := 306643047286786}
noncomputable def t21 : RBox := {lo := -22763106357385, hi := 22763106357385}
noncomputable def t22 : RBox := {lo := -1650697079642, hi := 1650697079642}
noncomputable def t23 : RBox := {lo := -117241594549, hi := 117241594549}
noncomputable def t24 : RBox := {lo := -8170982054, hi := 8170982054}
noncomputable def t25 : RBox := {lo := -559347652, hi := 559347652}
noncomputable def t26 : RBox := {lo := -37618692, hi := 37618692}
noncomputable def t27 : RBox := {lo := -2484664, hi := 2484664}
noncomputable def t28 : RBox := {lo := -161035, hi := 161035}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 29638183521361191053993960230, hi := 29638183521502957680243285541}
noncomputable def t1 : RBox := {lo := -12130576189885279152767110166, hi := -12130576189830510924840312032}
noncomputable def t2 : RBox := {lo := -9497638281121372668531232352, hi := -9497638281105280131703376165}
noncomputable def t3 : RBox := {lo := 2455808624338792727126241068, hi := 2455808624342598464307178112}
noncomputable def t4 : RBox := {lo := 1314178851290225969129284992, hi := 1314178851290978474188014773}
noncomputable def t5 : RBox := {lo := -129015579529547095534390849, hi := -129015579529419258077042366}
noncomputable def t6 : RBox := {lo := -76722590015314831068630556, hi := -76722590015295789871945880}
noncomputable def t7 : RBox := {lo := 3256805168679249629280439, hi := 3256805168681775459947950}
noncomputable def tr8 : RBox := {lo := -1142567497394338112201783090, hi := 1142567497394338112201783090}
noncomputable def t8 : RBox := {lo := -1989579292022545115762849, hi := 6936729281371023467026319}
noncomputable def tr9 : RBox := {lo := -429035170759864269207836261, hi := 429035170759864269207836261}
noncomputable def t9 : RBox := {lo := -906454529351895042841180, hi := 769464106428857664343813}
noncomputable def tr10 : RBox := {lo := -147751113260532258274768477, hi := 147751113260532258274768477}
noncomputable def t10 : RBox := {lo := -195732801983444507487099, hi := 92843591103535851217917}
noncomputable def t11 : RBox := {lo := -834783007497098432118138, hi := 834783007497098432118138}
noncomputable def t12 : RBox := {lo := -91138538715420847058098, hi := 91138538715420847058098}
noncomputable def t13 : RBox := {lo := -9373199443828439527322, hi := 9373199443828439527322}
noncomputable def t14 : RBox := {lo := -912111747117539833158, hi := 912111747117539833158}
noncomputable def t15 : RBox := {lo := -84339555928767524402, hi := 84339555928767524402}
noncomputable def t16 : RBox := {lo := -7441404478306131261, hi := 7441404478306131261}
noncomputable def t17 : RBox := {lo := -629113109510099325, hi := 629113109510099325}
noncomputable def t18 : RBox := {lo := -51175531188269501, hi := 51175531188269501}
noncomputable def t19 : RBox := {lo := -4022077847157108, hi := 4022077847157108}
noncomputable def t20 : RBox := {lo := -306643047286786, hi := 306643047286786}
noncomputable def t21 : RBox := {lo := -22763106357385, hi := 22763106357385}
noncomputable def t22 : RBox := {lo := -1650697079642, hi := 1650697079642}
noncomputable def t23 : RBox := {lo := -117241594549, hi := 117241594549}
noncomputable def t24 : RBox := {lo := -8170982054, hi := 8170982054}
noncomputable def t25 : RBox := {lo := -559347652, hi := 559347652}
noncomputable def t26 : RBox := {lo := -37618692, hi := 37618692}
noncomputable def t27 : RBox := {lo := -2484664, hi := 2484664}
noncomputable def t28 : RBox := {lo := -161035, hi := 161035}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein25

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein27
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein27
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 28929288993229985313356265183, hi := 28929288993403452012686746439}
noncomputable def t1 : RBox := {lo := -12080982087626340009965678334, hi := -12080982087559345463646727088}
noncomputable def t2 : RBox := {lo := -9161000892551392829268707434, hi := -9161000892531711018759031544}
noncomputable def t3 : RBox := {lo := 2470854680265563235768870969, hi := 2470854680270217371786067013}
noncomputable def t4 : RBox := {lo := 1258792798416188555149157977, hi := 1258792798417108764129102893}
noncomputable def t5 : RBox := {lo := -136070654858536954653493470, hi := -136070654858380631544913071}
noncomputable def t6 : RBox := {lo := -73253593558777629223741823, hi := -73253593558754345320755268}
noncomputable def t7 : RBox := {lo := 3807142131614433360754015, hi := 3807142131617522012264174}
noncomputable def tr8 : RBox := {lo := -728815928958878777357237282, hi := 728815928958878777357237282}
noncomputable def t8 : RBox := {lo := -406633684498555347771173, hi := 5287240760493054529717172}
noncomputable def tr9 : RBox := {lo := -273586055473683921267866222, hi := 273586055473683921267866222}
noncomputable def t9 : RBox := {lo := -594319915571777109305213, hi := 474375613622340952710297}
noncomputable def tr10 : RBox := {lo := -94191747073031887938338274, hi := 94191747073031887938338274}
noncomputable def t10 : RBox := {lo := -142678018040181174330846, hi := 41290237961838258068390}
noncomputable def t11 : RBox := {lo := -826462401871455103132452, hi := 826462401871455103132452}
noncomputable def t12 : RBox := {lo := -89909022963477775641683, hi := 89909022963477775641683}
noncomputable def t13 : RBox := {lo := -9203579534301380843272, hi := 9203579534301380843272}
noncomputable def t14 : RBox := {lo := -890168433085651111959, hi := 890168433085651111959}
noncomputable def t15 : RBox := {lo := -81667185972791006988, hi := 81667185972791006988}
noncomputable def t16 : RBox := {lo := -7133969330518964885, hi := 7133969330518964885}
noncomputable def t17 : RBox := {lo := -595600727454733885, hi := 595600727454733885}
noncomputable def t18 : RBox := {lo := -47704585830818839, hi := 47704585830818839}
noncomputable def t19 : RBox := {lo := -3679656824384760, hi := 3679656824384760}
noncomputable def t20 : RBox := {lo := -274393575161513, hi := 274393575161513}
noncomputable def t21 : RBox := {lo := -19857565186914, hi := 19857565186914}
noncomputable def t22 : RBox := {lo := -1399802782276, hi := 1399802782276}
noncomputable def t23 : RBox := {lo := -96441529722, hi := 96441529722}
noncomputable def t24 : RBox := {lo := -6512766124, hi := 6512766124}
noncomputable def t25 : RBox := {lo := -432038233, hi := 432038233}
noncomputable def t26 : RBox := {lo := -28192908, hi := 28192908}
noncomputable def t27 : RBox := {lo := -1810811, hi := 1810811}
noncomputable def t28 : RBox := {lo := -114464, hi := 114464}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 29308395013571919211948121096, hi := 29308395013713855658857956451}
noncomputable def t1 : RBox := {lo := -12148835160149641206844218047, hi := -12148835160094808814216553504}
noncomputable def t2 : RBox := {lo := -9320738140558341721005888573, hi := -9320738140542230487177381033}
noncomputable def t3 : RBox := {lo := 2475454640760206917814823257, hi := 2475454640764017074144603440}
noncomputable def t4 : RBox := {lo := 1283591701646041422353363952, hi := 1283591701646794805487900263}
noncomputable def t5 : RBox := {lo := -134103441105821732604994753, hi := -134103441105693744608145398}
noncomputable def t6 : RBox := {lo := -74716527229043335668614836, hi := -74716527229024271748881359}
noncomputable def t7 : RBox := {lo := 3640150830399666786460396, hi := 3640150830402195683583897}
noncomputable def tr8 : RBox := {lo := -728815928958878777357237282, hi := 728815928958878777357237282}
noncomputable def t8 : RBox := {lo := -369036465002890643656529, hi := 5324837979988652257441112}
noncomputable def tr9 : RBox := {lo := -273586055473683921267866222, hi := 273586055473683921267866222}
noncomputable def t9 : RBox := {lo := -587212221373609432351700, hi := 481483307820501332090967}
noncomputable def tr10 : RBox := {lo := -94191747073031887938338274, hi := 94191747073031887938338274}
noncomputable def t10 : RBox := {lo := -143456314438875109710952, hi := 40511941563143592428876}
noncomputable def t11 : RBox := {lo := -826462401871455103132452, hi := 826462401871455103132452}
noncomputable def t12 : RBox := {lo := -89909022963477775641683, hi := 89909022963477775641683}
noncomputable def t13 : RBox := {lo := -9203579534301380843272, hi := 9203579534301380843272}
noncomputable def t14 : RBox := {lo := -890168433085651111959, hi := 890168433085651111959}
noncomputable def t15 : RBox := {lo := -81667185972791006988, hi := 81667185972791006988}
noncomputable def t16 : RBox := {lo := -7133969330518964885, hi := 7133969330518964885}
noncomputable def t17 : RBox := {lo := -595600727454733885, hi := 595600727454733885}
noncomputable def t18 : RBox := {lo := -47704585830818839, hi := 47704585830818839}
noncomputable def t19 : RBox := {lo := -3679656824384760, hi := 3679656824384760}
noncomputable def t20 : RBox := {lo := -274393575161513, hi := 274393575161513}
noncomputable def t21 : RBox := {lo := -19857565186914, hi := 19857565186914}
noncomputable def t22 : RBox := {lo := -1399802782276, hi := 1399802782276}
noncomputable def t23 : RBox := {lo := -96441529722, hi := 96441529722}
noncomputable def t24 : RBox := {lo := -6512766124, hi := 6512766124}
noncomputable def t25 : RBox := {lo := -432038233, hi := 432038233}
noncomputable def t26 : RBox := {lo := -28192908, hi := 28192908}
noncomputable def t27 : RBox := {lo := -1810811, hi := 1810811}
noncomputable def t28 : RBox := {lo := -114464, hi := 114464}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 28929288993229985313356265183, hi := 28929288993403452012686746439}
noncomputable def t1 : RBox := {lo := 24161964175118690927293454177, hi := 24161964175252680019931356667}
noncomputable def t2 : RBox := {lo := -36644003570205571317074829734, hi := -36644003570126844075036126177}
noncomputable def t3 : RBox := {lo := -19766837442161738974288536101, hi := -19766837442124505886150967753}
noncomputable def t4 : RBox := {lo := 20140684774659016882386527645, hi := 20140684774673740226065646281}
noncomputable def t5 : RBox := {lo := 4354260955468180209437218299, hi := 4354260955473182548911791022}
noncomputable def t6 : RBox := {lo := -4688229987761768270319476669, hi := -4688229987760278100528337189}
noncomputable def t7 : RBox := {lo := -487314192847042817569814256, hi := -487314192846647470176513981}
noncomputable def tr8 : RBox := {lo := -728815928958878777357237282, hi := 728815928958878777357237282}
noncomputable def t8 : RBox := {lo := -104098223231630169029420271, hi := 1353533634686221959607595917}
noncomputable def tr9 : RBox := {lo := -273586055473683921267866222, hi := 273586055473683921267866222}
noncomputable def t9 : RBox := {lo := -242880314174638567787671928, hi := 304291796772749879964269046}
noncomputable def tr10 : RBox := {lo := -94191747073031887938338274, hi := 94191747073031887938338274}
noncomputable def t10 : RBox := {lo := -146102290473145522514785846, hi := 42281203672922376262030869}
noncomputable def t11 : RBox := {lo := -1692594999032740051215259804, hi := 1692594999032740051215259804}
noncomputable def t12 : RBox := {lo := -368267358058404969028329713, hi := 368267358058404969028329713}
noncomputable def t13 : RBox := {lo := -75395723544996911868080822, hi := 75395723544996911868080822}
noncomputable def t14 : RBox := {lo := -14584519607675307818323276, hi := 14584519607675307818323276}
noncomputable def t15 : RBox := {lo := -2676070349956415716955635, hi := 2676070349956415716955635}
noncomputable def t16 : RBox := {lo := -467531814044890882677192, hi := 467531814044890882677192}
noncomputable def t17 : RBox := {lo := -78066578548946879717983, hi := 78066578548946879717983}
noncomputable def t18 : RBox := {lo := -12505470948034173484841, hi := 12505470948034173484841}
noncomputable def t19 : RBox := {lo := -1929199917143036737388, hi := 1929199917143036737388}
noncomputable def t20 : RBox := {lo := -287722517468558106377, hi := 287722517468558106377}
noncomputable def t21 : RBox := {lo := -41644332546865669400, hi := 41644332546865669400}
noncomputable def t22 : RBox := {lo := -5871198408907366325, hi := 5871198408907366325}
noncomputable def t23 : RBox := {lo := -809010187757680160, hi := 809010187757680160}
noncomputable def t24 : RBox := {lo := -109266084005681632, hi := 109266084005681632}
noncomputable def t25 : RBox := {lo := -14496797495949849, hi := 14496797495949849}
noncomputable def t26 : RBox := {lo := -1891993966608611, hi := 1891993966608611}
noncomputable def t27 : RBox := {lo := -243042902681483, hi := 243042902681483}
noncomputable def t28 : RBox := {lo := -30725956372471, hi := 30725956372471}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 29308395013571919211948121096, hi := 29308395013713855658857956451}
noncomputable def t1 : RBox := {lo := 24297670320189617628433107009, hi := 24297670320299282413688436093}
noncomputable def t2 : RBox := {lo := -37282952562233366884023554289, hi := -37282952562168921948709524133}
noncomputable def t3 : RBox := {lo := -19803637126112136593156827515, hi := -19803637126081655342518586057}
noncomputable def t4 : RBox := {lo := 20537467226336662757653823242, hi := 20537467226348716887806404206}
noncomputable def t5 : RBox := {lo := 4291310115382199827460652739, hi := 4291310115386295443359832072}
noncomputable def t6 : RBox := {lo := -4781857742658773482791349454, hi := -4781857742657553391928407012}
noncomputable def t7 : RBox := {lo := -465939306291481047498738780, hi := -465939306291157348666930704}
noncomputable def tr8 : RBox := {lo := -728815928958878777357237282, hi := 728815928958878777357237282}
noncomputable def t8 : RBox := {lo := -94473335040740004776071389, hi := 1363158522877094977904924468}
noncomputable def tr9 : RBox := {lo := -273586055473683921267866222, hi := 273586055473683921267866222}
noncomputable def t9 : RBox := {lo := -246519453604096682030574692, hi := 300652657343288029364070110}
noncomputable def tr10 : RBox := {lo := -94191747073031887938338274, hi := 94191747073031887938338274}
noncomputable def t10 : RBox := {lo := -146899265985408112344013964, hi := 41484228160659038647168137}
noncomputable def t11 : RBox := {lo := -1692594999032740051215259804, hi := 1692594999032740051215259804}
noncomputable def t12 : RBox := {lo := -368267358058404969028329713, hi := 368267358058404969028329713}
noncomputable def t13 : RBox := {lo := -75395723544996911868080822, hi := 75395723544996911868080822}
noncomputable def t14 : RBox := {lo := -14584519607675307818323276, hi := 14584519607675307818323276}
noncomputable def t15 : RBox := {lo := -2676070349956415716955635, hi := 2676070349956415716955635}
noncomputable def t16 : RBox := {lo := -467531814044890882677192, hi := 467531814044890882677192}
noncomputable def t17 : RBox := {lo := -78066578548946879717983, hi := 78066578548946879717983}
noncomputable def t18 : RBox := {lo := -12505470948034173484841, hi := 12505470948034173484841}
noncomputable def t19 : RBox := {lo := -1929199917143036737388, hi := 1929199917143036737388}
noncomputable def t20 : RBox := {lo := -287722517468558106377, hi := 287722517468558106377}
noncomputable def t21 : RBox := {lo := -41644332546865669400, hi := 41644332546865669400}
noncomputable def t22 : RBox := {lo := -5871198408907366325, hi := 5871198408907366325}
noncomputable def t23 : RBox := {lo := -809010187757680160, hi := 809010187757680160}
noncomputable def t24 : RBox := {lo := -109266084005681632, hi := 109266084005681632}
noncomputable def t25 : RBox := {lo := -14496797495949849, hi := 14496797495949849}
noncomputable def t26 : RBox := {lo := -1891993966608611, hi := 1891993966608611}
noncomputable def t27 : RBox := {lo := -243042902681483, hi := 243042902681483}
noncomputable def t28 : RBox := {lo := -30725956372471, hi := 30725956372471}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein27

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein28
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein28
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 53572065653605471163481495577, hi := 53572065653779362113488256454}
noncomputable def t1 : RBox := {lo := 169561061694486737598116094022, hi := 169561061694688183391607635874}
noncomputable def t2 : RBox := {lo := 89522630108250704633950529379, hi := 89522630108428237475608418526}
noncomputable def t3 : RBox := {lo := -161344202786787510373601088985, hi := -161344202786661570299260587956}
noncomputable def t4 : RBox := {lo := -128484391152766544543076037707, hi := -128484391152691842762221453565}
noncomputable def t5 : RBox := {lo := 64578024435592254792230079600, hi := 64578024435630325661419307102}
noncomputable def t6 : RBox := {lo := 63661121625194689313764607265, hi := 63661121625211701289032594851}
noncomputable def t7 : RBox := {lo := -14600916086764974747375777778, hi := -14600916086758204552852360775}
noncomputable def tr8 : RBox := {lo := -583317053256357189680567802, hi := 583317053256357189680567802}
noncomputable def t8 : RBox := {lo := -32959788579715799069888989955, hi := -3060232435846498396282852568}
noncomputable def tr9 : RBox := {lo := -218934359068331366565401467, hi := 218934359068331366565401467}
noncomputable def t9 : RBox := {lo := -6292552990910282725827201296, hi := 10540591499488817082477624227}
noncomputable def tr10 : RBox := {lo := -75365738378018125404513893, hi := 75365738378018125404513893}
noncomputable def t10 : RBox := {lo := -1108807378404120305639285454, hi := 7583129116681259198826308762}
noncomputable def tr11 : RBox := {lo := -23959747803008070727398235, hi := 23959747803008070727398235}
noncomputable def t11 : RBox := {lo := -2293706629503702921410202363, hi := 1851212749460690100801475673}
noncomputable def t12 : RBox := {lo := -47551748981776413753898836465, hi := 47551748981776413753898836465}
noncomputable def t13 : RBox := {lo := -14578471500289312856490453923, hi := 14578471500289312856490453923}
noncomputable def t14 : RBox := {lo := -4220780499850943816803078776, hi := 4220780499850943816803078776}
noncomputable def t15 : RBox := {lo := -1158366745494303787974643957, hi := 1158366745494303787974643957}
noncomputable def t16 : RBox := {lo := -302446302716274629369327260, hi := 302446302716274629369327260}
noncomputable def t17 : RBox := {lo := -75396249374312909453520699, hi := 75396249374312909453520699}
noncomputable def t18 : RBox := {lo := -18009576036600048324944622, hi := 18009576036600048324944622}
noncomputable def t19 : RBox := {lo := -4136995935440357267488668, hi := 4136995935440357267488668}
noncomputable def t20 : RBox := {lo := -917275826786287346187836, hi := 917275826786287346187836}
noncomputable def t21 : RBox := {lo := -197048374827896082858002, hi := 197048374827896082858002}
noncomputable def t22 : RBox := {lo := -41163784493358540938996, hi := 41163784493358540938996}
noncomputable def t23 : RBox := {lo := -8392059223461790609972, hi := 8392059223461790609972}
noncomputable def t24 : RBox := {lo := -1675046444258822050151, hi := 1675046444258822050151}
noncomputable def t25 : RBox := {lo := -328210851349012800663, hi := 328210851349012800663}
noncomputable def t26 : RBox := {lo := -63256426471434251136, hi := 63256426471434251136}
noncomputable def t27 : RBox := {lo := -12005859662292129143, hi := 12005859662292129143}
noncomputable def t28 : RBox := {lo := -2244844860502577062, hi := 2244844860502577062}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 54596086286414276157629956797, hi := 54596086286556366769529502400}
noncomputable def t1 : RBox := {lo := 173267231542336682125204232031, hi := 173267231542501354948145795936}
noncomputable def t2 : RBox := {lo := 92681381616187175613694721686, hi := 92681381616332330157110801330}
noncomputable def t3 : RBox := {lo := -163724387595077585600657986431, hi := -163724387594974602910157740608}
noncomputable def t4 : RBox := {lo := -132369364958306795205733795922, hi := -132369364958245706768335251306}
noncomputable def t5 : RBox := {lo := 64776955170409267760084874679, hi := 64776955170440401834798376568}
noncomputable def t6 : RBox := {lo := 65485213001990402244613822611, hi := 65485213002004314720283351868}
noncomputable def t7 : RBox := {lo := -14366235057888390940101585897, hi := -14366235057882854242317229525}
noncomputable def tr8 : RBox := {lo := -583317053256357189680567802, hi := 583317053256357189680567802}
noncomputable def t8 : RBox := {lo := -33409359046836491817371859608, hi := -3509802902967633979947623916}
noncomputable def tr9 : RBox := {lo := -218934359068331366565401467, hi := 218934359068331366565401467}
noncomputable def t9 : RBox := {lo := -6418338087775682420911137007, hi := 10414806402623272614693288274}
noncomputable def tr10 : RBox := {lo := -75365738378018125404513893, hi := 75365738378018125404513893}
noncomputable def t10 : RBox := {lo := -1030332550963118175973099781, hi := 7661603944122217859009779201}
noncomputable def tr11 : RBox := {lo := -23959747803008070727398235, hi := 23959747803008070727398235}
noncomputable def t11 : RBox := {lo := -2268041930336048725092328254, hi := 1876877448628332225540424362}
noncomputable def t12 : RBox := {lo := -47551748981776413753898836465, hi := 47551748981776413753898836465}
noncomputable def t13 : RBox := {lo := -14578471500289312856490453923, hi := 14578471500289312856490453923}
noncomputable def t14 : RBox := {lo := -4220780499850943816803078776, hi := 4220780499850943816803078776}
noncomputable def t15 : RBox := {lo := -1158366745494303787974643957, hi := 1158366745494303787974643957}
noncomputable def t16 : RBox := {lo := -302446302716274629369327260, hi := 302446302716274629369327260}
noncomputable def t17 : RBox := {lo := -75396249374312909453520699, hi := 75396249374312909453520699}
noncomputable def t18 : RBox := {lo := -18009576036600048324944622, hi := 18009576036600048324944622}
noncomputable def t19 : RBox := {lo := -4136995935440357267488668, hi := 4136995935440357267488668}
noncomputable def t20 : RBox := {lo := -917275826786287346187836, hi := 917275826786287346187836}
noncomputable def t21 : RBox := {lo := -197048374827896082858002, hi := 197048374827896082858002}
noncomputable def t22 : RBox := {lo := -41163784493358540938996, hi := 41163784493358540938996}
noncomputable def t23 : RBox := {lo := -8392059223461790609972, hi := 8392059223461790609972}
noncomputable def t24 : RBox := {lo := -1675046444258822050151, hi := 1675046444258822050151}
noncomputable def t25 : RBox := {lo := -328210851349012800663, hi := 328210851349012800663}
noncomputable def t26 : RBox := {lo := -63256426471434251136, hi := 63256426471434251136}
noncomputable def t27 : RBox := {lo := -12005859662292129143, hi := 12005859662292129143}
noncomputable def t28 : RBox := {lo := -2244844860502577062, hi := 2244844860502577062}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 53572065653605471163481495577, hi := 53572065653779362113488256454}
noncomputable def t1 : RBox := {lo := -56520353898229394463869211958, hi := -56520353898162245866038698007}
noncomputable def t2 : RBox := {lo := 9946958900916744959327836597, hi := 9946958900936470830623157614}
noncomputable def t3 : RBox := {lo := 5975711214320798899972614368, hi := 5975711214325463347170410704}
noncomputable def t4 : RBox := {lo := -1586227051268722772136741207, hi := -1586227051267800527928659920}
noncomputable def t5 : RBox := {lo := -265753186977902574738351059, hi := -265753186977745904494773990}
noncomputable def t6 : RBox := {lo := 87326641461172413324779982, hi := 87326641461195749367671598}
noncomputable def t7 : RBox := {lo := 6676230492344858048857961, hi := 6676230492347953702503785}
noncomputable def tr8 : RBox := {lo := -583317053256357189680567802, hi := 583317053256357189680567802}
noncomputable def t8 : RBox := {lo := -5023592223703063415620941, hi := -466427745137402590501882}
noncomputable def tr9 : RBox := {lo := -218934359068331366565401467, hi := 218934359068331366565401467}
noncomputable def t9 : RBox := {lo := -535517527789910942563513, hi := 319694812320798797227415}
noncomputable def tr10 : RBox := {lo := -75365738378018125404513893, hi := 75365738378018125404513893}
noncomputable def t10 : RBox := {lo := -18777750315909165365024, hi := 128420957453661521767114}
noncomputable def tr11 : RBox := {lo := -23959747803008070727398235, hi := 23959747803008070727398235}
noncomputable def t11 : RBox := {lo := -10450150154734147915582, hi := 12948041059141294638974}
noncomputable def t12 : RBox := {lo := -89477004938979893824336, hi := 89477004938979893824336}
noncomputable def t13 : RBox := {lo := -9143988702596219747499, hi := 9143988702596219747499}
noncomputable def t14 : RBox := {lo := -882460350433160619859, hi := 882460350433160619859}
noncomputable def t15 : RBox := {lo := -80728570161776349096, hi := 80728570161776349096}
noncomputable def t16 : RBox := {lo := -7026000951762960747, hi := 7026000951762960747}
noncomputable def t17 : RBox := {lo := -583832694824095193, hi := 583832694824095193}
noncomputable def t18 : RBox := {lo := -46485863675114117, hi := 46485863675114117}
noncomputable def t19 : RBox := {lo := -3559436540659536, hi := 3559436540659536}
noncomputable def t20 : RBox := {lo := -263072137905406, hi := 263072137905406}
noncomputable def t21 : RBox := {lo := -18837640661253, hi := 18837640661253}
noncomputable def t22 : RBox := {lo := -1311739788467, hi := 1311739788467}
noncomputable def t23 : RBox := {lo := -89141447400, hi := 89141447400}
noncomputable def t24 : RBox := {lo := -5930847266, hi := 5930847266}
noncomputable def t25 : RBox := {lo := -387366062, hi := 387366062}
noncomputable def t26 : RBox := {lo := -24885825, hi := 24885825}
noncomputable def t27 : RBox := {lo := -1574416, hi := 1574416}
noncomputable def t28 : RBox := {lo := -98128, hi := 98128}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 54596086286414276157629956797, hi := 54596086286556366769529502400}
noncomputable def t1 : RBox := {lo := -57755743847500451649381931979, hi := -57755743847445560708401410677}
noncomputable def t2 : RBox := {lo := 10297931290687463957077191298, hi := 10297931290703592239678977926}
noncomputable def t3 : RBox := {lo := 6063866207221281589265101504, hi := 6063866207225095762987332831}
noncomputable def t4 : RBox := {lo := -1634189690843293767972022172, hi := -1634189690842539589732533966}
noncomputable def t5 : RBox := {lo := -266571831977120995204931591, hi := -266571831976992871440678496}
noncomputable def t6 : RBox := {lo := 89828824419739920774504557, hi := 89828824419759005103269345}
noncomputable def t7 : RBox := {lo := 6568923208908483878517251, hi := 6568923208911015519022216}
noncomputable def tr8 : RBox := {lo := -583317053256357189680567802, hi := 583317053256357189680567802}
noncomputable def t8 : RBox := {lo := -5092113861733956990911730, hi := -534949383168363661019299}
noncomputable def tr9 : RBox := {lo := -218934359068331366565401467, hi := 218934359068331366565401467}
noncomputable def t9 : RBox := {lo := -529126982808681228201661, hi := 326085357302021156374087}
noncomputable def tr10 : RBox := {lo := -75365738378018125404513893, hi := 75365738378018125404513893}
noncomputable def t10 : RBox := {lo := -17448772222444379684214, hi := 129749935547125571288418}
noncomputable def tr11 : RBox := {lo := -23959747803008070727398235, hi := 23959747803008070727398235}
noncomputable def t11 : RBox := {lo := -10595028132727803606838, hi := 12803163081147570803301}
noncomputable def t12 : RBox := {lo := -89477004938979893824336, hi := 89477004938979893824336}
noncomputable def t13 : RBox := {lo := -9143988702596219747499, hi := 9143988702596219747499}
noncomputable def t14 : RBox := {lo := -882460350433160619859, hi := 882460350433160619859}
noncomputable def t15 : RBox := {lo := -80728570161776349096, hi := 80728570161776349096}
noncomputable def t16 : RBox := {lo := -7026000951762960747, hi := 7026000951762960747}
noncomputable def t17 : RBox := {lo := -583832694824095193, hi := 583832694824095193}
noncomputable def t18 : RBox := {lo := -46485863675114117, hi := 46485863675114117}
noncomputable def t19 : RBox := {lo := -3559436540659536, hi := 3559436540659536}
noncomputable def t20 : RBox := {lo := -263072137905406, hi := 263072137905406}
noncomputable def t21 : RBox := {lo := -18837640661253, hi := 18837640661253}
noncomputable def t22 : RBox := {lo := -1311739788467, hi := 1311739788467}
noncomputable def t23 : RBox := {lo := -89141447400, hi := 89141447400}
noncomputable def t24 : RBox := {lo := -5930847266, hi := 5930847266}
noncomputable def t25 : RBox := {lo := -387366062, hi := 387366062}
noncomputable def t26 : RBox := {lo := -24885825, hi := 24885825}
noncomputable def t27 : RBox := {lo := -1574416, hi := 1574416}
noncomputable def t28 : RBox := {lo := -98128, hi := 98128}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein28

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein3
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 134242755693171941492068971114, hi := 134242755693383098939399762064}
noncomputable def t1 : RBox := {lo := -137916843240331210161755586204, hi := -137916843240239936221490871463}
noncomputable def t2 : RBox := {lo := 19488633629458117577531696464, hi := 19488633629490507071289033369}
noncomputable def t3 : RBox := {lo := 18226648970922046096416564470, hi := 18226648970932246506931486906}
noncomputable def t4 : RBox := {lo := -4576132383250642799382753521, hi := -4576132383247690549461407426}
noncomputable def t5 : RBox := {lo := -1016592280814678145610881564, hi := -1016592280813886794567813345}
noncomputable def t6 : RBox := {lo := 358704014898911668109771351, hi := 358704014899108752629000758}
noncomputable def t7 : RBox := {lo := 41515278542564412279531244, hi := 41515278542610175089651726}
noncomputable def t8 : RBox := {lo := -18732754848597353618114946, hi := -18732754848587466630153335}
noncomputable def t9 : RBox := {lo := -1102344607945639953787152, hi := -1102344607943659854343142}
noncomputable def t10 : RBox := {lo := 686043774428057984795082, hi := 686043774428424408140758}
noncomputable def t11 : RBox := {lo := 11152949049564792416932, hi := 11152949049627547300395}
noncomputable def t12 : RBox := {lo := -21940771376996794397866072, hi := 21940771376996794397866072}
noncomputable def t13 : RBox := {lo := -4043086167462381503002572, hi := 4043086167462381503002572}
noncomputable def t14 : RBox := {lo := -715864126238454682678554, hi := 715864126238454682678554}
noncomputable def t15 : RBox := {lo := -122249712386770544494617, hi := 122249712386770544494617}
noncomputable def t16 : RBox := {lo := -20198686864620612491610, hi := 20198686864620612491610}
noncomputable def t17 : RBox := {lo := -3236965951437818359099, hi := 3236965951437818359099}
noncomputable def t18 : RBox := {lo := -504105662040223246579, hi := 504105662040223246579}
noncomputable def t19 : RBox := {lo := -76398703323662302251, hi := 76398703323662302251}
noncomputable def t20 : RBox := {lo := -11279056507469007889, hi := 11279056507469007889}
noncomputable def t21 : RBox := {lo := -1623305987221238879, hi := 1623305987221238879}
noncomputable def t22 : RBox := {lo := -227882158301826892, hi := 227882158301826892}
noncomputable def t23 : RBox := {lo := -31218112438688220, hi := 31218112438688220}
noncomputable def t24 : RBox := {lo := -4175288966584807, hi := 4175288966584807}
noncomputable def t25 : RBox := {lo := -545457456936434, hi := 545457456936434}
noncomputable def t26 : RBox := {lo := -69641010703742, hi := 69641010703742}
noncomputable def t27 : RBox := {lo := -8694835330545, hi := 8694835330545}
noncomputable def t28 : RBox := {lo := -1062269013594, hi := 1062269013594}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 109691133335343636536425348365, hi := 109691133335528244037722977195}
noncomputable def t1 : RBox := {lo := -105256841164242425896515790845, hi := -105256841164159297909392383384}
noncomputable def t2 : RBox := {lo := 6221733600071639115390314718, hi := 6221733600102851815361339760}
noncomputable def t3 : RBox := {lo := 18568290326722164687390443039, hi := 18568290326732641268887686896}
noncomputable def t4 : RBox := {lo := -3563772131706537110756825806, hi := -3563772131703326305994618464}
noncomputable def t5 : RBox := {lo := -1240821690830606770311970559, hi := -1240821690829708309941855865}
noncomputable def t6 : RBox := {lo := 357850385719485676255413734, hi := 357850385719715991683111728}
noncomputable def t7 : RBox := {lo := 47255598420455691280433566, hi := 47255598420510142650643063}
noncomputable def t8 : RBox := {lo := -19118964625187745380596812, hi := -19118964625175856362178512}
noncomputable def t9 : RBox := {lo := -1201516671788532377365337, hi := -1201516671786137202463064}
noncomputable def t10 : RBox := {lo := 695136152118674668907297, hi := 695136152119119337631399}
noncomputable def t11 : RBox := {lo := 13881874338393649074382, hi := 13881874338469939497891}
noncomputable def t12 : RBox := {lo := -21940771376996794397866072, hi := 21940771376996794397866072}
noncomputable def t13 : RBox := {lo := -4043086167462381503002572, hi := 4043086167462381503002572}
noncomputable def t14 : RBox := {lo := -715864126238454682678554, hi := 715864126238454682678554}
noncomputable def t15 : RBox := {lo := -122249712386770544494617, hi := 122249712386770544494617}
noncomputable def t16 : RBox := {lo := -20198686864620612491610, hi := 20198686864620612491610}
noncomputable def t17 : RBox := {lo := -3236965951437818359099, hi := 3236965951437818359099}
noncomputable def t18 : RBox := {lo := -504105662040223246579, hi := 504105662040223246579}
noncomputable def t19 : RBox := {lo := -76398703323662302251, hi := 76398703323662302251}
noncomputable def t20 : RBox := {lo := -11279056507469007889, hi := 11279056507469007889}
noncomputable def t21 : RBox := {lo := -1623305987221238879, hi := 1623305987221238879}
noncomputable def t22 : RBox := {lo := -227882158301826892, hi := 227882158301826892}
noncomputable def t23 : RBox := {lo := -31218112438688220, hi := 31218112438688220}
noncomputable def t24 : RBox := {lo := -4175288966584807, hi := 4175288966584807}
noncomputable def t25 : RBox := {lo := -545457456936434, hi := 545457456936434}
noncomputable def t26 : RBox := {lo := -69641010703742, hi := 69641010703742}
noncomputable def t27 : RBox := {lo := -8694835330545, hi := 8694835330545}
noncomputable def t28 : RBox := {lo := -1062269013594, hi := 1062269013594}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 134242755693171941492068971114, hi := 134242755693383098939399762064}
noncomputable def t1 : RBox := {lo := 275833686480479872442981742926, hi := 275833686480662420323511172408}
noncomputable def t2 : RBox := {lo := 77954534517832470310126785858, hi := 77954534517962028285156133474}
noncomputable def t3 : RBox := {lo := -145813191767457972055451895244, hi := -145813191767376368771332515767}
noncomputable def t4 : RBox := {lo := -73218118132010284790124056321, hi := -73218118131963048791382518818}
noncomputable def t5 : RBox := {lo := 32530952986044377426170027066, hi := 32530952986069700659548210030}
noncomputable def t6 : RBox := {lo := 22957056953530346759025366511, hi := 22957056953542960168256048455}
noncomputable def t7 : RBox := {lo := -5313955653454102411475420919, hi := -5313955653448244771779999321}
noncomputable def t8 : RBox := {lo := -4795585241240922526237426153, hi := -4795585241238391457319253921}
noncomputable def t9 : RBox := {lo := 564400439267153845423689022, hi := 564400439268167656339021475}
noncomputable def t10 : RBox := {lo := 702508825014331376430164333, hi := 702508825014706593936135892}
noncomputable def t11 : RBox := {lo := -22841239653637216871208438, hi := -22841239653508694869878163}
noncomputable def t12 : RBox := {lo := -89869399560178869853659429231, hi := 89869399560178869853659429231}
noncomputable def t13 : RBox := {lo := -33120961883851829272597065973, hi := 33120961883851829272597065973}
noncomputable def t14 : RBox := {lo := -11728717844290841521005417025, hi := 11728717844290841521005417025}
noncomputable def t15 : RBox := {lo := -4005878575489697201999608859, hi := 4005878575489697201999608859}
noncomputable def t16 : RBox := {lo := -1323741142359776460250142926, hi := 1323741142359776460250142926}
noncomputable def t17 : RBox := {lo := -424275601186857727963730598, hi := 424275601186857727963730598}
noncomputable def t18 : RBox := {lo := -132148274669872282750965635, hi := 132148274669872282750965635}
noncomputable def t19 : RBox := {lo := -40054923368156261122308451, hi := 40054923368156261122308451}
noncomputable def t20 : RBox := {lo := -11826947956375822415775753, hi := 11826947956375822415775753}
noncomputable def t21 : RBox := {lo := -3404319397712995555990714, hi := 3404319397712995555990714}
noncomputable def t22 : RBox := {lo := -955807048093985739496594, hi := 955807048093985739496594}
noncomputable def t23 : RBox := {lo := -261876507748079506096636, hi := 261876507748079506096636}
noncomputable def t24 : RBox := {lo := -70049724854810084957006, hi := 70049724854810084957006}
noncomputable def t25 : RBox := {lo := -18302515147666469904221, hi := 18302515147666469904221}
noncomputable def t26 : RBox := {lo := -4673529116139955813959, hi := 4673529116139955813959}
noncomputable def t27 : RBox := {lo := -1167001043399812052418, hi := 1167001043399812052418}
noncomputable def t28 : RBox := {lo := -285150667058617221983, hi := 285150667058617221983}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 109691133335343636536425348365, hi := 109691133335528244037722977195}
noncomputable def t1 : RBox := {lo := 210513682328318595818784766769, hi := 210513682328484851793031581690}
noncomputable def t2 : RBox := {lo := 24886934400286556461561258874, hi := 24886934400411407261445359040}
noncomputable def t3 : RBox := {lo := -148546322613861130151101495167, hi := -148546322613777317499123544319}
noncomputable def t4 : RBox := {lo := -57020354107304593772109212887, hi := -57020354107253220895913895427}
noncomputable def t5 : RBox := {lo := 39706294106550665918139387697, hi := 39706294106579416649983057877}
noncomputable def t6 : RBox := {lo := 22902424686047083280346479004, hi := 22902424686061823467719150568}
noncomputable def t7 : RBox := {lo := -6048716597825298259282312010, hi := -6048716597818328483895496498}
noncomputable def t8 : RBox := {lo := -4894454944048062817432783801, hi := -4894454944045019228717699143}
noncomputable def t9 : RBox := {lo := 615176535954502247661088944, hi := 615176535955728577211052542}
noncomputable def t10 : RBox := {lo := 711819419769522860961072446, hi := 711819419769978201734552253}
noncomputable def t11 : RBox := {lo := -28430078645186436091679337, hi := -28430078645030193304336294}
noncomputable def t12 : RBox := {lo := -89869399560178869853659429231, hi := 89869399560178869853659429231}
noncomputable def t13 : RBox := {lo := -33120961883851829272597065973, hi := 33120961883851829272597065973}
noncomputable def t14 : RBox := {lo := -11728717844290841521005417025, hi := 11728717844290841521005417025}
noncomputable def t15 : RBox := {lo := -4005878575489697201999608859, hi := 4005878575489697201999608859}
noncomputable def t16 : RBox := {lo := -1323741142359776460250142926, hi := 1323741142359776460250142926}
noncomputable def t17 : RBox := {lo := -424275601186857727963730598, hi := 424275601186857727963730598}
noncomputable def t18 : RBox := {lo := -132148274669872282750965635, hi := 132148274669872282750965635}
noncomputable def t19 : RBox := {lo := -40054923368156261122308451, hi := 40054923368156261122308451}
noncomputable def t20 : RBox := {lo := -11826947956375822415775753, hi := 11826947956375822415775753}
noncomputable def t21 : RBox := {lo := -3404319397712995555990714, hi := 3404319397712995555990714}
noncomputable def t22 : RBox := {lo := -955807048093985739496594, hi := 955807048093985739496594}
noncomputable def t23 : RBox := {lo := -261876507748079506096636, hi := 261876507748079506096636}
noncomputable def t24 : RBox := {lo := -70049724854810084957006, hi := 70049724854810084957006}
noncomputable def t25 : RBox := {lo := -18302515147666469904221, hi := 18302515147666469904221}
noncomputable def t26 : RBox := {lo := -4673529116139955813959, hi := 4673529116139955813959}
noncomputable def t27 : RBox := {lo := -1167001043399812052418, hi := 1167001043399812052418}
noncomputable def t28 : RBox := {lo := -285150667058617221983, hi := 285150667058617221983}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein3

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein31
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein31
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 396427817358115097325289800663, hi := 396427817358291435691510236148}
noncomputable def t1 : RBox := {lo := -88217117868090127536194025242, hi := -88217117867954057736117572392}
noncomputable def t2 : RBox := {lo := -254756789813020923967088303435, hi := -254756789812941007092650859716}
noncomputable def t3 : RBox := {lo := 37012221145507912524956559054, hi := 37012221145545702383756043696}
noncomputable def t4 : RBox := {lo := 70023235008623339743378908236, hi := 70023235008638282866359242167}
noncomputable def t5 : RBox := {lo := -6113201029827714522699659362, hi := -6113201029822637238183758730}
noncomputable def tr6 : RBox := {lo := -1595574541314512198583916129, hi := 1595574541314512198583916129}
noncomputable def t6 : RBox := {lo := -12426989432135384731531185053, hi := -9235840349504847671181159701}
noncomputable def tr7 : RBox := {lo := -730532592140359898388862477, hi := 730532592140359898388862477}
noncomputable def t7 : RBox := {lo := -133602055107308959007806168, hi := 1327463129173812219596153184}
noncomputable def tr8 : RBox := {lo := -301261453327846246821723796, hi := 301261453327846246821723796}
noncomputable def t8 : RBox := {lo := 775423127211655802478209831, hi := 1377946033867444335569661335}
noncomputable def tr9 : RBox := {lo := -113019595441228187975959620, hi := 113019595441228187975959620}
noncomputable def t9 : RBox := {lo := -150717377729198793039746676, hi := 75321813153278513163462827}
noncomputable def tr10 : RBox := {lo := -38890056305794465335597165, hi := 38890056305794465335597165}
noncomputable def t10 : RBox := {lo := -113805918366965769537442860, hi := -36025805755372649558015392}
noncomputable def tr11 : RBox := {lo := -12359268881528133451052428, hi := 12359268881528133451052428}
noncomputable def t11 : RBox := {lo := -10631773177397223151575126, hi := 14086764585659819349267152}
noncomputable def t12 : RBox := {lo := -363070699164326615018086872, hi := 363070699164326615018086872}
noncomputable def t13 : RBox := {lo := -73962271777329974046821796, hi := 73962271777329974046821796}
noncomputable def t14 : RBox := {lo := -14213721997609591849798918, hi := 14213721997609591849798918}
noncomputable def t15 : RBox := {lo := -2585773992524154980080041, hi := 2585773992524154980080041}
noncomputable def t16 : RBox := {lo := -446759975292680258207762, hi := 446759975292680258207762}
noncomputable def t17 : RBox := {lo := -73538835195571904113332, hi := 73538835195571904113332}
noncomputable def t18 : RBox := {lo := -11567724912324847730582, hi := 11567724912324847730582}
noncomputable def t19 : RBox := {lo := -1744203475531886507303, hi := 1744203475531886507303}
noncomputable def t20 : RBox := {lo := -252881220492250857440, hi := 252881220492250857440}
noncomputable def t21 : RBox := {lo := -35367081633198004494, hi := 35367081633198004494}
noncomputable def t22 : RBox := {lo := -4787259615656135378, hi := 4787259615656135378}
noncomputable def t23 : RBox := {lo := -629309525621986588, hi := 629309525621986588}
noncomputable def t24 : RBox := {lo := -80618018826638037, hi := 80618018826638037}
noncomputable def t25 : RBox := {lo := -10098538453300210, hi := 10098538453300210}
noncomputable def t26 : RBox := {lo := -1240816760230138, hi := 1240816760230138}
noncomputable def t27 : RBox := {lo := -149953099101626, hi := 149953099101626}
noncomputable def t28 : RBox := {lo := -17861124354033, hi := 17861124354033}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 410384815005698034344155213549, hi := 410384815005840965527488845717}
noncomputable def t1 : RBox := {lo := -89299770091835364755824532919, hi := -89299770091724946366337383644}
noncomputable def t2 : RBox := {lo := -264193115054059525768340347339, hi := -264193115053994642098939833641}
noncomputable def t3 : RBox := {lo := 37023094851742236318780283718, hi := 37023094851772924420821480994}
noncomputable def t4 : RBox := {lo := 72686748275000481334929150156, hi := 72686748275012617375237311163}
noncomputable def t5 : RBox := {lo := -5975206155344995310243668287, hi := -5975206155340871717246398124}
noncomputable def tr6 : RBox := {lo := -1595574541314512198583916129, hi := 1595574541314512198583916129}
noncomputable def t6 : RBox := {lo := -12846268396986379028540237134, hi := -9655119314356126195443103514}
noncomputable def tr7 : RBox := {lo := -730532592140359898388862477, hi := 730532592140359898388862477}
noncomputable def t7 : RBox := {lo := -171140162084975839289290726, hi := 1289925022196069888874047314}
noncomputable def tr8 : RBox := {lo := -301261453327846246821723796, hi := 301261453327846246821723796}
noncomputable def t8 : RBox := {lo := 817306530861319695703099649, hi := 1419829437517090164562225539}
noncomputable def tr9 : RBox := {lo := -113019595441228187975959620, hi := 113019595441228187975959620}
noncomputable def t9 : RBox := {lo := -146209744677340089918116475, hi := 79829446205133276313086420}
noncomputable def tr10 : RBox := {lo := -38890056305794465335597165, hi := 38890056305794465335597165}
noncomputable def t10 : RBox := {lo := -116730932096266323117801739, hi := -38950819484673992514511785}
noncomputable def tr11 : RBox := {lo := -12359268881528133451052428, hi := 12359268881528133451052428}
noncomputable def t11 : RBox := {lo := -10977853565005649380164083, hi := 13740684198051246829061020}
noncomputable def t12 : RBox := {lo := -363070699164326615018086872, hi := 363070699164326615018086872}
noncomputable def t13 : RBox := {lo := -73962271777329974046821796, hi := 73962271777329974046821796}
noncomputable def t14 : RBox := {lo := -14213721997609591849798918, hi := 14213721997609591849798918}
noncomputable def t15 : RBox := {lo := -2585773992524154980080041, hi := 2585773992524154980080041}
noncomputable def t16 : RBox := {lo := -446759975292680258207762, hi := 446759975292680258207762}
noncomputable def t17 : RBox := {lo := -73538835195571904113332, hi := 73538835195571904113332}
noncomputable def t18 : RBox := {lo := -11567724912324847730582, hi := 11567724912324847730582}
noncomputable def t19 : RBox := {lo := -1744203475531886507303, hi := 1744203475531886507303}
noncomputable def t20 : RBox := {lo := -252881220492250857440, hi := 252881220492250857440}
noncomputable def t21 : RBox := {lo := -35367081633198004494, hi := 35367081633198004494}
noncomputable def t22 : RBox := {lo := -4787259615656135378, hi := 4787259615656135378}
noncomputable def t23 : RBox := {lo := -629309525621986588, hi := 629309525621986588}
noncomputable def t24 : RBox := {lo := -80618018826638037, hi := 80618018826638037}
noncomputable def t25 : RBox := {lo := -10098538453300210, hi := 10098538453300210}
noncomputable def t26 : RBox := {lo := -1240816760230138, hi := 1240816760230138}
noncomputable def t27 : RBox := {lo := -149953099101626, hi := 149953099101626}
noncomputable def t28 : RBox := {lo := -17861124354033, hi := 17861124354033}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 396427817358115097325289800663, hi := 396427817358291435691510236148}
noncomputable def t1 : RBox := {lo := 132325676801931086604176358588, hi := 132325676802135191304291037863}
noncomputable def t2 : RBox := {lo := -573202777079297078925948682729, hi := -573202777079117265958464434361}
noncomputable def t3 : RBox := {lo := -124916246366216745545176647474, hi := -124916246366089204771728386807}
noncomputable def t4 : RBox := {lo := 354492627231155657450855722944, hi := 354492627231231307010943663471}
noncomputable def t5 : RBox := {lo := 46422120320215651527457917855, hi := 46422120320254207156750538281}
noncomputable def tr6 : RBox := {lo := -1595574541314512198583916129, hi := 1595574541314512198583916129}
noncomputable def t6 : RBox := {lo := -141551176500417116707597404745, hi := -105201993981078655504547897219}
noncomputable def tr7 : RBox := {lo := -730532592140359898388862477, hi := 730532592140359898388862477}
noncomputable def t7 : RBox := {lo := -22680952058618182220756148543, hi := 2282716363435036666797438199}
noncomputable def tr8 : RBox := {lo := -301261453327846246821723796, hi := 301261453327846246821723796}
noncomputable def t8 : RBox := {lo := 19873246631389350468982557426, hi := 35315249719548055803408390699}
noncomputable def tr9 : RBox := {lo := -113019595441228187975959620, hi := 113019595441228187975959620}
noncomputable def t9 : RBox := {lo := -2895623531828087841008669578, hi := 5794082316101210631643230125}
noncomputable def tr10 : RBox := {lo := -38890056305794465335597165, hi := 38890056305794465335597165}
noncomputable def t10 : RBox := {lo := -6562622728174767309977015079, hi := -2077429496141601156007080939}
noncomputable def tr11 : RBox := {lo := -12359268881528133451052428, hi := 12359268881528133451052428}
noncomputable def t11 : RBox := {lo := -1218470745144472665168275477, hi := 919622423367375922671913499}
noncomputable def t12 : RBox := {lo := -47107093611960180813434351891, hi := 47107093611960180813434351891}
noncomputable def t13 : RBox := {lo := -14394500857769538111847053988, hi := 14394500857769538111847053988}
noncomputable def t14 : RBox := {lo := -4149401348216842768569389712, hi := 4149401348216842768569389712}
noncomputable def t15 : RBox := {lo := -1132294633232049409874126003, hi := 1132294633232049409874126003}
noncomputable def t16 : RBox := {lo := -293450195471052557636680464, hi := 293450195471052557636680464}
noncomputable def t17 : RBox := {lo := -72454964935198155024841805, hi := 72454964935198155024841805}
noncomputable def t18 : RBox := {lo := -17095846718408106363802409, hi := 17095846718408106363802409}
noncomputable def t19 : RBox := {lo := -3866616230427148851881964, hi := 3866616230427148851881964}
noncomputable def t20 : RBox := {lo := -840894980352613288021724, hi := 840894980352613288021724}
noncomputable def t21 : RBox := {lo := -176406939336102112504016, hi := 176406939336102112504016}
noncomputable def t22 : RBox := {lo := -35817451325097945676707, hi := 35817451325097945676707}
noncomputable def t23 : RBox := {lo := -7062578106899883956562, hi := 7062578106899883956562}
noncomputable def t24 : RBox := {lo := -1357132773949141042559, hi := 1357132773949141042559}
noncomputable def t25 : RBox := {lo := -254999894008141724024, hi := 254999894008141724024}
noncomputable def t26 : RBox := {lo := -46998109251959411980, hi := 46998109251959411980}
noncomputable def t27 : RBox := {lo := -8519604618663829526, hi := 8519604618663829526}
noncomputable def t28 : RBox := {lo := -1522173117322706802, hi := 1522173117322706802}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 410384815005698034344155213549, hi := 410384815005840965527488845717}
noncomputable def t1 : RBox := {lo := 133949655137587419549506075466, hi := 133949655137753047133736799379}
noncomputable def t2 : RBox := {lo := -594434508871633932978765781513, hi := -594434508871487944722614625692}
noncomputable def t3 : RBox := {lo := -124952945124733619920272498355, hi := -124952945124630047575883457548}
noncomputable def t4 : RBox := {lo := 367976663142189936758078822664, hi := 367976663142251375462138887763}
noncomputable def t5 : RBox := {lo := 45374221742119744602839835754, hi := 45374221742151058137162856055}
noncomputable def tr6 : RBox := {lo := -1595574541314512198583916129, hi := 1595574541314512198583916129}
noncomputable def t6 : RBox := {lo := -146327025959422973621966138605, hi := -109977843440087749944969100964}
noncomputable def tr7 : RBox := {lo := -730532592140359898388862477, hi := 730532592140359898388862477}
noncomputable def t7 : RBox := {lo := -22039578308928162866933917780, hi := 2924090113123766879106865764}
noncomputable def tr8 : RBox := {lo := -301261453327846246821723796, hi := 301261453327846246821723796}
noncomputable def t8 : RBox := {lo := 20946672456957494232453268738, hi := 36388675545115736600362350631}
noncomputable def tr9 : RBox := {lo := -113019595441228187975959620, hi := 113019595441228187975959620}
noncomputable def t9 : RBox := {lo := -3068912089171168511075156260, hi := 5620793758757978495816965972}
noncomputable def tr10 : RBox := {lo := -38890056305794465335597165, hi := 38890056305794465335597165}
noncomputable def t10 : RBox := {lo := -6731293759133232532991284069, hi := -2246100527100111898427154680}
noncomputable def tr11 : RBox := {lo := -12359268881528133451052428, hi := 12359268881528133451052428}
noncomputable def t11 : RBox := {lo := -1188535636539152452161949468, hi := 949557531972683481810511139}
noncomputable def t12 : RBox := {lo := -47107093611960180813434351891, hi := 47107093611960180813434351891}
noncomputable def t13 : RBox := {lo := -14394500857769538111847053988, hi := 14394500857769538111847053988}
noncomputable def t14 : RBox := {lo := -4149401348216842768569389712, hi := 4149401348216842768569389712}
noncomputable def t15 : RBox := {lo := -1132294633232049409874126003, hi := 1132294633232049409874126003}
noncomputable def t16 : RBox := {lo := -293450195471052557636680464, hi := 293450195471052557636680464}
noncomputable def t17 : RBox := {lo := -72454964935198155024841805, hi := 72454964935198155024841805}
noncomputable def t18 : RBox := {lo := -17095846718408106363802409, hi := 17095846718408106363802409}
noncomputable def t19 : RBox := {lo := -3866616230427148851881964, hi := 3866616230427148851881964}
noncomputable def t20 : RBox := {lo := -840894980352613288021724, hi := 840894980352613288021724}
noncomputable def t21 : RBox := {lo := -176406939336102112504016, hi := 176406939336102112504016}
noncomputable def t22 : RBox := {lo := -35817451325097945676707, hi := 35817451325097945676707}
noncomputable def t23 : RBox := {lo := -7062578106899883956562, hi := 7062578106899883956562}
noncomputable def t24 : RBox := {lo := -1357132773949141042559, hi := 1357132773949141042559}
noncomputable def t25 : RBox := {lo := -254999894008141724024, hi := 254999894008141724024}
noncomputable def t26 : RBox := {lo := -46998109251959411980, hi := 46998109251959411980}
noncomputable def t27 : RBox := {lo := -8519604618663829526, hi := 8519604618663829526}
noncomputable def t28 : RBox := {lo := -1522173117322706802, hi := 1522173117322706802}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein31

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein33
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein33
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 395227717385759961591205982004, hi := 395227717385939799419758436240}
noncomputable def t1 : RBox := {lo := 129937201918270946082577168839, hi := 129937201918478844357427499864}
noncomputable def t2 : RBox := {lo := -572554774795451885208224186353, hi := -572554774795268821943915788754}
noncomputable def t3 : RBox := {lo := -122017634357690900372539731556, hi := -122017634357561078953523258493}
noncomputable def t4 : RBox := {lo := 354589043272525642262193430557, hi := 354589043272602641512315520165}
noncomputable def t5 : RBox := {lo := 44946035146666974401429061265, hi := 44946035146706219937809932805}
noncomputable def tr6 : RBox := {lo := -1033339679297547063192977693, hi := 1033339679297547063192977693}
noncomputable def t6 : RBox := {lo := -134671973237440369753504968627, hi := -111131203668425585128689678836}
noncomputable def tr7 : RBox := {lo := -472929364761718766176575957, hi := 472929364761718766176575957}
noncomputable def t7 : RBox := {lo := -17063905251812994917836487104, hi := -903022115339153669948582961}
noncomputable def tr8 : RBox := {lo := -194962356813489477136288679, hi := 194962356813489477136288679}
noncomputable def t8 : RBox := {lo := 22469995638882034345608793806, hi := 32463339568988482202955725742}
noncomputable def tr9 : RBox := {lo := -73118819746921046531747332, hi := 73118819746921046531747332}
noncomputable def t9 : RBox := {lo := -1640634051058389708043328694, hi := 3981232078155894678345955158}
noncomputable def tr10 : RBox := {lo := -25153474459011621003745446, hi := 25153474459011621003745446}
noncomputable def t10 : RBox := {lo := -5746812960521941347213489100, hi := -2845860786048692798555899705}
noncomputable def tr11 : RBox := {lo := -7991902354459712621332914, hi := 7991902354459712621332914}
noncomputable def t11 : RBox := {lo := -795651522963982569108555018, hi := 586908561396900974677950332}
noncomputable def t12 : RBox := {lo := -46939733625600342871073523762, hi := 46939733625600342871073523762}
noncomputable def t13 : RBox := {lo := -14325273944965435803399662012, hi := 14325273944965435803399662012}
noncomputable def t14 : RBox := {lo := -4122547382498648728361320336, hi := 4122547382498648728361320336}
noncomputable def t15 : RBox := {lo := -1122487668878055295737428716, hi := 1122487668878055295737428716}
noncomputable def t16 : RBox := {lo := -290066870738915377148187494, hi := 290066870738915377148187494}
noncomputable def t17 : RBox := {lo := -71348940079428091398830425, hi := 71348940079428091398830425}
noncomputable def t18 : RBox := {lo := -16752295692802850447624612, hi := 16752295692802850447624612}
noncomputable def t19 : RBox := {lo := -3764968040736910512304789, hi := 3764968040736910512304789}
noncomputable def t20 : RBox := {lo := -812182741993809472235986, hi := 812182741993809472235986}
noncomputable def t21 : RBox := {lo := -168648330431872783378767, hi := 168648330431872783378767}
noncomputable def t22 : RBox := {lo := -33808057854417327530838, hi := 33808057854417327530838}
noncomputable def t23 : RBox := {lo := -6562935926769463852608, hi := 6562935926769463852608}
noncomputable def t24 : RBox := {lo := -1237663451307691708881, hi := 1237663451307691708881}
noncomputable def t25 : RBox := {lo := -227489596311237854163, hi := 227489596311237854163}
noncomputable def t26 : RBox := {lo := -40889139706780378980, hi := 40889139706780378980}
noncomputable def t27 : RBox := {lo := -7209743405788544081, hi := 7209743405788544081}
noncomputable def t28 : RBox := {lo := -1250666140180536284, hi := 1250666140180536284}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 413132907156193137248008392033, hi := 413132907156337197092179967504}
noncomputable def t1 : RBox := {lo := 138794524586707093405828046616, hi := 138794524586874000297966255048}
noncomputable def t2 : RBox := {lo := -597530514445852291259996248673, hi := -597530514445705186914073796451}
noncomputable def t3 : RBox := {lo := -131854892940674363293911289793, hi := -131854892940570001943936373890}
noncomputable def t4 : RBox := {lo := 369753019859223744111948967984, hi := 369753019859285651406612940297}
noncomputable def t5 : RBox := {lo := 49653134072823650563801802443, hi := 49653134072855204146176722227}
noncomputable def tr6 : RBox := {lo := -1033339679297547063192977693, hi := 1033339679297547063192977693}
noncomputable def t6 : RBox := {lo := -140006500497126807885815012512, hi := -116465730928115463084778248546}
noncomputable def tr7 : RBox := {lo := -472929364761718766176575957, hi := 472929364761718766176575957}
noncomputable def t7 : RBox := {lo := -18417328550782952408091838523, hi := -2256445414310481566409059616}
noncomputable def tr8 : RBox := {lo := -194962356813489477136288679, hi := 194962356813489477136288679}
noncomputable def t8 : RBox := {lo := 23678355810949965020139617069, hi := 33671699741055920388257081044}
noncomputable def tr9 : RBox := {lo := -73118819746921046531747332, hi := 73118819746921046531747332}
noncomputable def t9 : RBox := {lo := -1376352370323839032551494007, hi := 4245513758890284091970065007}
noncomputable def tr10 : RBox := {lo := -25153474459011621003745446, hi := 25153474459011621003745446}
noncomputable def t10 : RBox := {lo := -5939388614488620029288148716, hi := -3038436440015419993243968702}
noncomputable def tr11 : RBox := {lo := -7991902354459712621332914, hi := 7991902354459712621332914}
noncomputable def t11 : RBox := {lo := -833374057530900407152623719, hi := 549186026829969634717089547}
noncomputable def t12 : RBox := {lo := -46939733625600342871073523762, hi := 46939733625600342871073523762}
noncomputable def t13 : RBox := {lo := -14325273944965435803399662012, hi := 14325273944965435803399662012}
noncomputable def t14 : RBox := {lo := -4122547382498648728361320336, hi := 4122547382498648728361320336}
noncomputable def t15 : RBox := {lo := -1122487668878055295737428716, hi := 1122487668878055295737428716}
noncomputable def t16 : RBox := {lo := -290066870738915377148187494, hi := 290066870738915377148187494}
noncomputable def t17 : RBox := {lo := -71348940079428091398830425, hi := 71348940079428091398830425}
noncomputable def t18 : RBox := {lo := -16752295692802850447624612, hi := 16752295692802850447624612}
noncomputable def t19 : RBox := {lo := -3764968040736910512304789, hi := 3764968040736910512304789}
noncomputable def t20 : RBox := {lo := -812182741993809472235986, hi := 812182741993809472235986}
noncomputable def t21 : RBox := {lo := -168648330431872783378767, hi := 168648330431872783378767}
noncomputable def t22 : RBox := {lo := -33808057854417327530838, hi := 33808057854417327530838}
noncomputable def t23 : RBox := {lo := -6562935926769463852608, hi := 6562935926769463852608}
noncomputable def t24 : RBox := {lo := -1237663451307691708881, hi := 1237663451307691708881}
noncomputable def t25 : RBox := {lo := -227489596311237854163, hi := 227489596311237854163}
noncomputable def t26 : RBox := {lo := -40889139706780378980, hi := 40889139706780378980}
noncomputable def t27 : RBox := {lo := -7209743405788544081, hi := 7209743405788544081}
noncomputable def t28 : RBox := {lo := -1250666140180536284, hi := 1250666140180536284}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 395227717385759961591205982004, hi := 395227717385939799419758436240}
noncomputable def t1 : RBox := {lo := -86624801278985896238284999909, hi := -86624801278847297388384779226}
noncomputable def t2 : RBox := {lo := -254468788797978615648099638379, hi := -254468788797897254197295906113}
noncomputable def t3 : RBox := {lo := 36153373142981060430673558072, hi := 36153373143019526036308068609}
noncomputable def t4 : RBox := {lo := 70042280152597657730803640604, hi := 70042280152612867459222818798}
noncomputable def t5 : RBox := {lo := -5918819443187650362180731892, hi := -5918819443182482225702592430}
noncomputable def tr6 : RBox := {lo := -1033339679297547063192977693, hi := 1033339679297547063192977693}
noncomputable def t6 : RBox := {lo := -11823053891901486507852288055, hi := -9756374533304852466716240666}
noncomputable def tr7 : RBox := {lo := -472929364761718766176575957, hi := 472929364761718766176575957}
noncomputable def t7 : RBox := {lo := 52851774468866790010708102, hi := 998710503992713008451335322}
noncomputable def tr8 : RBox := {lo := -194962356813489477136288679, hi := 194962356813489477136288679}
noncomputable def t8 : RBox := {lo := 876744228555677608973609391, hi := 1266668942182754373412081358}
noncomputable def tr9 : RBox := {lo := -73118819746921046531747332, hi := 73118819746921046531747332}
noncomputable def t9 : RBox := {lo := -103560982777819340309563026, hi := 42676656716044075116505832}
noncomputable def tr10 : RBox := {lo := -25153474459011621003745446, hi := 25153474459011621003745446}
noncomputable def t10 : RBox := {lo := -99658528875585834468773609, hi := -49351579957558323184494933}
noncomputable def tr11 : RBox := {lo := -7991902354459712621332914, hi := 7991902354459712621332914}
noncomputable def t11 : RBox := {lo := -6785261583548426990806744, hi := 9198543125371788974887075}
noncomputable def t12 : RBox := {lo := -361780797737583295981900443, hi := 361780797737583295981900443}
noncomputable def t13 : RBox := {lo := -73606567901960173754910411, hi := 73606567901960173754910411}
noncomputable def t14 : RBox := {lo := -14121734076649432761423265, hi := 14121734076649432761423265}
noncomputable def t15 : RBox := {lo := -2563378237366519688971715, hi := 2563378237366519688971715}
noncomputable def t16 : RBox := {lo := -441609070310966499789464, hi := 441609070310966499789464}
noncomputable def t17 : RBox := {lo := -72416265063029220396969, hi := 72416265063029220396969}
noncomputable def t18 : RBox := {lo := -11335264723425896113982, hi := 11335264723425896113982}
noncomputable def t19 : RBox := {lo := -1698350689743612861834, hi := 1698350689743612861834}
noncomputable def t20 : RBox := {lo := -244246627530126076516, hi := 244246627530126076516}
noncomputable def t21 : RBox := {lo := -33811590927964850998, hi := 33811590927964850998}
noncomputable def t22 : RBox := {lo := -4518689746548450098, hi := 4518689746548450098}
noncomputable def t23 : RBox := {lo := -584789015037979950, hi := 584789015037979950}
noncomputable def t24 : RBox := {lo := -73521159708065903, hi := 73521159708065903}
noncomputable def t25 : RBox := {lo := -9009072121423814, hi := 9009072121423814}
noncomputable def t26 : RBox := {lo := -1079531297473408, hi := 1079531297473408}
noncomputable def t27 : RBox := {lo := -126898302892730, hi := 126898302892730}
noncomputable def t28 : RBox := {lo := -14675271295313, hi := 14675271295313}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 413132907156193137248008392033, hi := 413132907156337197092179967504}
noncomputable def t1 : RBox := {lo := -92529683057916000198644170032, hi := -92529683057804728937218697744}
noncomputable def t2 : RBox := {lo := -265569117531489907226664999410, hi := -265569117531424527517366131756}
noncomputable def t3 : RBox := {lo := 39068116426835556131536703375, hi := 39068116426866478013010752531}
noncomputable def t4 : RBox := {lo := 73037633552439258096187450466, hi := 73037633552451486697602556108}
noncomputable def t5 : RBox := {lo := -6538684322351302603611749429, hi := -6538684322347147399348385507}
noncomputable def tr6 : RBox := {lo := -1033339679297547063192977693, hi := 1033339679297547063192977693}
noncomputable def t6 : RBox := {lo := -12291380016208663518096242525, hi := -10224700657612331464232932657}
noncomputable def tr7 : RBox := {lo := -472929364761718766176575957, hi := 472929364761718766176575957}
noncomputable def t7 : RBox := {lo := 132064477838016296525084422, hi := 1077923207361782308292526443}
noncomputable def tr8 : RBox := {lo := -194962356813489477136288679, hi := 194962356813489477136288679}
noncomputable def t8 : RBox := {lo := 923892560219965103666474923, hi := 1313817273847022651942358291}
noncomputable def tr9 : RBox := {lo := -73118819746921046531747332, hi := 73118819746921046531747332}
noncomputable def t9 : RBox := {lo := -110435555786812246867280053, hi := 35802083707046973767533655}
noncomputable def tr10 : RBox := {lo := -25153474459011621003745446, hi := 25153474459011621003745446}
noncomputable def t10 : RBox := {lo := -102998085339910022354164580, hi := -52691136421883352352822638}
noncomputable def tr11 : RBox := {lo := -7991902354459712621332914, hi := 7991902354459712621332914}
noncomputable def t11 : RBox := {lo := -6349150609086113859679246, hi := 9634654099833946010085259}
noncomputable def t12 : RBox := {lo := -361780797737583295981900443, hi := 361780797737583295981900443}
noncomputable def t13 : RBox := {lo := -73606567901960173754910411, hi := 73606567901960173754910411}
noncomputable def t14 : RBox := {lo := -14121734076649432761423265, hi := 14121734076649432761423265}
noncomputable def t15 : RBox := {lo := -2563378237366519688971715, hi := 2563378237366519688971715}
noncomputable def t16 : RBox := {lo := -441609070310966499789464, hi := 441609070310966499789464}
noncomputable def t17 : RBox := {lo := -72416265063029220396969, hi := 72416265063029220396969}
noncomputable def t18 : RBox := {lo := -11335264723425896113982, hi := 11335264723425896113982}
noncomputable def t19 : RBox := {lo := -1698350689743612861834, hi := 1698350689743612861834}
noncomputable def t20 : RBox := {lo := -244246627530126076516, hi := 244246627530126076516}
noncomputable def t21 : RBox := {lo := -33811590927964850998, hi := 33811590927964850998}
noncomputable def t22 : RBox := {lo := -4518689746548450098, hi := 4518689746548450098}
noncomputable def t23 : RBox := {lo := -584789015037979950, hi := 584789015037979950}
noncomputable def t24 : RBox := {lo := -73521159708065903, hi := 73521159708065903}
noncomputable def t25 : RBox := {lo := -9009072121423814, hi := 9009072121423814}
noncomputable def t26 : RBox := {lo := -1079531297473408, hi := 1079531297473408}
noncomputable def t27 : RBox := {lo := -126898302892730, hi := 126898302892730}
noncomputable def t28 : RBox := {lo := -14675271295313, hi := 14675271295313}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein33

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein36
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein36
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 52426170716289159934331211820, hi := 52426170716481916365157812188}
noncomputable def t1 : RBox := {lo := -55581467500208741724445772633, hi := -55581467500134756147820649715}
noncomputable def t2 : RBox := {lo := 9997482414171668750067763525, hi := 9997482414193349447334937333}
noncomputable def t3 : RBox := {lo := 5820263902555906938481700804, hi := 5820263902561028643674973696}
noncomputable def tr4 : RBox := {lo := -1797366677298254339026286668, hi := 1797366677298254339026286668}
noncomputable def t4 : RBox := {lo := -1690572071041722764824134520, hi := -1465901236378428577093212980}
noncomputable def tr5 : RBox := {lo := -1054748594041481953701852891, hi := 1054748594041481953701852891}
noncomputable def t5 : RBox := {lo := -288345560368785275787074630, hi := -222423773241020638464269611}
noncomputable def tr6 : RBox := {lo := -542205561747256519505331368, hi := 542205561747256519505331368}
noncomputable def t6 : RBox := {lo := 78505306548487620666794207, hi := 95449230353115021161421130}
noncomputable def tr7 : RBox := {lo := -248007659112966961373842623, hi := 248007659112966961373842623}
noncomputable def t7 : RBox := {lo := 4325629047989256110644267, hi := 8200748721632768003775457}
noncomputable def tr8 : RBox := {lo := -102187287443684063655955502, hi := 102187287443684063655955502}
noncomputable def t8 : RBox := {lo := -3063469735856202019372389, hi := -2265131552702012794156543}
noncomputable def tr9 : RBox := {lo := -38307059161154352730149430, hi := 38307059161154352730149430}
noncomputable def t9 : RBox := {lo := -172742991348237789749619, hi := -23106041499934151029172}
noncomputable def tr10 : RBox := {lo := -13172692487444001619504985, hi := 13172692487444001619504985}
noncomputable def t10 : RBox := {lo := 40235275232920764615564, hi := 65963190247464284204049}
noncomputable def tr11 : RBox := {lo := -4183834238406027061996438, hi := 4183834238406027061996438}
noncomputable def t11 : RBox := {lo := -990636605535078486950, hi := 3095139017908720217424}
noncomputable def t12 : RBox := {lo := -88050869421777572522194, hi := 88050869421777572522194}
noncomputable def t13 : RBox := {lo := -8947333922685233817253, hi := 8947333922685233817253}
noncomputable def t14 : RBox := {lo := -857029939340576458208, hi := 857029939340576458208}
noncomputable def t15 : RBox := {lo := -77632643843105102825, hi := 77632643843105102825}
noncomputable def t16 : RBox := {lo := -6669954225551631815, hi := 6669954225551631815}
noncomputable def t17 : RBox := {lo := -545032650142071095, hi := 545032650142071095}
noncomputable def t18 : RBox := {lo := -42468327468036483, hi := 42468327468036483}
noncomputable def t19 : RBox := {lo := -3163188611309559, hi := 3163188611309559}
noncomputable def t20 : RBox := {lo := -225761628138761, hi := 225761628138761}
noncomputable def t21 : RBox := {lo := -15476837523320, hi := 15476837523320}
noncomputable def t22 : RBox := {lo := -1021592911047, hi := 1021592911047}
noncomputable def t23 : RBox := {lo := -65092026637, hi := 65092026637}
noncomputable def t24 : RBox := {lo := -4013972563, hi := 4013972563}
noncomputable def t25 : RBox := {lo := -240228394, hi := 240228394}
noncomputable def t26 : RBox := {lo := -13994330, hi := 13994330}
noncomputable def t27 : RBox := {lo := -795957, hi := 795957}
noncomputable def t28 : RBox := {lo := -44340, hi := 44340}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 55576760806685359727950294215, hi := 55576760806833877625784852719}
noncomputable def t1 : RBox := {lo := -58795876162262332422903458726, hi := -58795876162205007933275776527}
noncomputable def t2 : RBox := {lo := 10464075089447804768444857775, hi := 10464075089464641100825115616}
noncomputable def t3 : RBox := {lo := 6194872543394980673083087183, hi := 6194872543398961614002693623}
noncomputable def tr4 : RBox := {lo := -1797366677298254339026286668, hi := 1797366677298254339026286668}
noncomputable def t4 : RBox := {lo := -1772573321117334816270061366, hi := -1547902486454265894915494309}
noncomputable def tr5 : RBox := {lo := -1054748594041481953701852891, hi := 1054748594041481953701852891}
noncomputable def t5 : RBox := {lo := -307290205088959007857801753, hi := -241368417961232647976646243}
noncomputable def tr6 : RBox := {lo := -542205561747256519505331368, hi := 542205561747256519505331368}
noncomputable def t6 : RBox := {lo := 83193150443962139632666557, hi := 100137074248583831225195686}
noncomputable def tr7 : RBox := {lo := -248007659112966961373842623, hi := 248007659112966961373842623}
noncomputable def t7 : RBox := {lo := 4902354393540312354597746, hi := 8777474067183065274325582}
noncomputable def tr8 : RBox := {lo := -102187287443684063655955502, hi := 102187287443684063655955502}
noncomputable def t8 : RBox := {lo := -3211433092753347532357987, hi := -2413094909599249362638948}
noncomputable def tr9 : RBox := {lo := -38307059161154352730149430, hi := 38307059161154352730149430}
noncomputable def t9 : RBox := {lo := -184774507636044784902388, hi := -35137557787751103377189}
noncomputable def tr10 : RBox := {lo := -13172692487444001619504985, hi := 13172692487444001619504985}
noncomputable def t10 : RBox := {lo := 43265304187579719615676, hi := 68993219202122238472647}
noncomputable def tr11 : RBox := {lo := -4183834238406027061996438, hi := 4183834238406027061996438}
noncomputable def t11 : RBox := {lo := -805051455784256284190, hi := 3280724167659449335755}
noncomputable def t12 : RBox := {lo := -88050869421777572522194, hi := 88050869421777572522194}
noncomputable def t13 : RBox := {lo := -8947333922685233817253, hi := 8947333922685233817253}
noncomputable def t14 : RBox := {lo := -857029939340576458208, hi := 857029939340576458208}
noncomputable def t15 : RBox := {lo := -77632643843105102825, hi := 77632643843105102825}
noncomputable def t16 : RBox := {lo := -6669954225551631815, hi := 6669954225551631815}
noncomputable def t17 : RBox := {lo := -545032650142071095, hi := 545032650142071095}
noncomputable def t18 : RBox := {lo := -42468327468036483, hi := 42468327468036483}
noncomputable def t19 : RBox := {lo := -3163188611309559, hi := 3163188611309559}
noncomputable def t20 : RBox := {lo := -225761628138761, hi := 225761628138761}
noncomputable def t21 : RBox := {lo := -15476837523320, hi := 15476837523320}
noncomputable def t22 : RBox := {lo := -1021592911047, hi := 1021592911047}
noncomputable def t23 : RBox := {lo := -65092026637, hi := 65092026637}
noncomputable def t24 : RBox := {lo := -4013972563, hi := 4013972563}
noncomputable def t25 : RBox := {lo := -240228394, hi := 240228394}
noncomputable def t26 : RBox := {lo := -13994330, hi := 13994330}
noncomputable def t27 : RBox := {lo := -795957, hi := 795957}
noncomputable def t28 : RBox := {lo := -44340, hi := 44340}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 52426170716289159934331211820, hi := 52426170716481916365157812188}
noncomputable def t1 : RBox := {lo := 166744402500404268443461949145, hi := 166744402500626225173337317898}
noncomputable def t2 : RBox := {lo := 89977341727545018750609871729, hi := 89977341727740145026014435995}
noncomputable def t3 : RBox := {lo := -157147125369147773379224289782, hi := -157147125369009487339005921711}
noncomputable def tr4 : RBox := {lo := -1797366677298254339026286668, hi := 1797366677298254339026286668}
noncomputable def t4 : RBox := {lo := -136936337754379543950754896095, hi := -118738000146652714744550251425}
noncomputable def tr5 : RBox := {lo := -1054748594041481953701852891, hi := 1054748594041481953701852891}
noncomputable def t5 : RBox := {lo := 54048976897568015146817515662, hi := 70067971169614822016259135007}
noncomputable def tr6 : RBox := {lo := -542205561747256519505331368, hi := 542205561747256519505331368}
noncomputable def t6 : RBox := {lo := 57230368473847475466092977483, hi := 69582488927420850426676003087}
noncomputable def tr7 : RBox := {lo := -248007659112966961373842623, hi := 248007659112966961373842623}
noncomputable def t7 : RBox := {lo := -17935037454210863624256922768, hi := -9460150727952503113979012766}
noncomputable def tr8 : RBox := {lo := -102187287443684063655955502, hi := 102187287443684063655955502}
noncomputable def t8 : RBox := {lo := -20099424936952541449102238719, hi := -14861528117277905942461085107}
noncomputable def tr9 : RBox := {lo := -38307059161154352730149430, hi := 38307059161154352730149430}
noncomputable def t9 : RBox := {lo := 454796214843203894707208968, hi := 3400100298707364415641750239}
noncomputable def tr10 : RBox := {lo := -13172692487444001619504985, hi := 13172692487444001619504985}
noncomputable def t10 : RBox := {lo := 2375852767228738229784497166, hi := 3895060420922518517964871756}
noncomputable def tr11 : RBox := {lo := -4183834238406027061996438, hi := 4183834238406027061996438}
noncomputable def t11 : RBox := {lo := -548294591605476060355929664, hi := 175488302760722548727584951}
noncomputable def t12 : RBox := {lo := -46793842096378894918766913353, hi := 46793842096378894918766913353}
noncomputable def t13 : RBox := {lo := -14264940261617290035222848399, hi := 14264940261617290035222848399}
noncomputable def t14 : RBox := {lo := -4099147631937857641734979784, hi := 4099147631937857641734979784}
noncomputable def t15 : RBox := {lo := -1113943586668837711657210604, hi := 1113943586668837711657210604}
noncomputable def t16 : RBox := {lo := -287119658630092165815552628, hi := 287119658630092165815552628}
noncomputable def t17 : RBox := {lo := -70385605279669034351869203, hi := 70385605279669034351869203}
noncomputable def t18 : RBox := {lo := -16453100194678825906419940, hi := 16453100194678825906419940}
noncomputable def t19 : RBox := {lo := -3676452235778340063267296, hi := 3676452235778340063267296}
noncomputable def t20 : RBox := {lo := -787182123338594070900422, hi := 787182123338594070900422}
noncomputable def t21 : RBox := {lo := -161893186959370361506375, hi := 161893186959370361506375}
noncomputable def t22 : RBox := {lo := -32058668037672876068172, hi := 32058668037672876068172}
noncomputable def t23 : RBox := {lo := -6127970303894711358004, hi := 6127970303894711358004}
noncomputable def t24 : RBox := {lo := -1133664410226523058330, hi := 1133664410226523058330}
noncomputable def t25 : RBox := {lo := -203542781882395719468, hi := 203542781882395719468}
noncomputable def t26 : RBox := {lo := -35571707206776473197, hi := 35571707206776473197}
noncomputable def t27 : RBox := {lo := -6069644414832718076, hi := 6069644414832718076}
noncomputable def t28 : RBox := {lo := -1014355712285277065, hi := 1014355712285277065}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 55576760806685359727950294215, hi := 55576760806833877625784852719}
noncomputable def t1 : RBox := {lo := 176387628486615023799827329582, hi := 176387628486786997268710376177}
noncomputable def t2 : RBox := {lo := 94176675805030242916003719981, hi := 94176675805181769907426040542}
noncomputable def t3 : RBox := {lo := -167261558671771963578072727815, hi := -167261558671664478173243353961}
noncomputable def tr4 : RBox := {lo := -1797366677298254339026286668, hi := 1797366677298254339026286668}
noncomputable def t4 : RBox := {lo := -143578439010504120117874970606, hi := -125380101402795537488155039079}
noncomputable def tr5 : RBox := {lo := -1054748594041481953701852891, hi := 1054748594041481953701852891}
noncomputable def t5 : RBox := {lo := 58652525564579533458325037124, hi := 74671519836617038909445825812}
noncomputable def tr6 : RBox := {lo := -542205561747256519505331368, hi := 542205561747256519505331368}
noncomputable def t6 : RBox := {lo := 60647806673648399792213920702, hi := 72999927127217612963167654878}
noncomputable def tr7 : RBox := {lo := -248007659112966961373842623, hi := 248007659112966961373842623}
noncomputable def t7 : RBox := {lo := -19196335784929363754950046468, hi := -10721449058672663119505272620}
noncomputable def tr8 : RBox := {lo := -102187287443684063655955502, hi := 102187287443684063655955502}
noncomputable def t8 : RBox := {lo := -21070212521554713159800750401, hi := -15832315701880675068274141902}
noncomputable def tr9 : RBox := {lo := -38307059161154352730149430, hi := 38307059161154352730149430}
noncomputable def t9 : RBox := {lo := 691612549936304967773212317, hi := 3636916633800269501233699314}
noncomputable def tr10 : RBox := {lo := -13172692487444001619504985, hi := 13172692487444001619504985}
noncomputable def t10 : RBox := {lo := 2554772946972394863586059966, hi := 4073980600666116059571302718}
noncomputable def tr11 : RBox := {lo := -4183834238406027061996438, hi := 4183834238406027061996438}
noncomputable def t11 : RBox := {lo := -581170444128368471480832089, hi := 142612450237813647975334830}
noncomputable def t12 : RBox := {lo := -46793842096378894918766913353, hi := 46793842096378894918766913353}
noncomputable def t13 : RBox := {lo := -14264940261617290035222848399, hi := 14264940261617290035222848399}
noncomputable def t14 : RBox := {lo := -4099147631937857641734979784, hi := 4099147631937857641734979784}
noncomputable def t15 : RBox := {lo := -1113943586668837711657210604, hi := 1113943586668837711657210604}
noncomputable def t16 : RBox := {lo := -287119658630092165815552628, hi := 287119658630092165815552628}
noncomputable def t17 : RBox := {lo := -70385605279669034351869203, hi := 70385605279669034351869203}
noncomputable def t18 : RBox := {lo := -16453100194678825906419940, hi := 16453100194678825906419940}
noncomputable def t19 : RBox := {lo := -3676452235778340063267296, hi := 3676452235778340063267296}
noncomputable def t20 : RBox := {lo := -787182123338594070900422, hi := 787182123338594070900422}
noncomputable def t21 : RBox := {lo := -161893186959370361506375, hi := 161893186959370361506375}
noncomputable def t22 : RBox := {lo := -32058668037672876068172, hi := 32058668037672876068172}
noncomputable def t23 : RBox := {lo := -6127970303894711358004, hi := 6127970303894711358004}
noncomputable def t24 : RBox := {lo := -1133664410226523058330, hi := 1133664410226523058330}
noncomputable def t25 : RBox := {lo := -203542781882395719468, hi := 203542781882395719468}
noncomputable def t26 : RBox := {lo := -35571707206776473197, hi := 35571707206776473197}
noncomputable def t27 : RBox := {lo := -6069644414832718076, hi := 6069644414832718076}
noncomputable def t28 : RBox := {lo := -1014355712285277065, hi := 1014355712285277065}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein36

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein37
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein37
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 27971407153270454829625746199, hi := 27971407153471271516527398288}
noncomputable def t1 : RBox := {lo := 22975589182996943943718916002, hi := 22975589183150764515492748523}
noncomputable def t2 : RBox := {lo := -35799590280912181433032348485, hi := -35799590280822112131043398197}
noncomputable def t3 : RBox := {lo := -18659639448003787754966765178, hi := -18659639447961248800729364514}
noncomputable def tr4 : RBox := {lo := -1452687575038373477846949182, hi := 1452687575038373477846949182}
noncomputable def t4 : RBox := {lo := 18269376187487400116945154208, hi := 21174751337580962213617333480}
noncomputable def tr5 : RBox := {lo := -852272187863596681075941712, hi := 852272187863596681075941712}
noncomputable def t5 : RBox := {lo := 3160462380914480501602014604, hi := 4865006756647388104406072324}
noncomputable def tr6 : RBox := {lo := -438025165280374769114116401, hi := 438025165280374769114116401}
noncomputable def t6 : RBox := {lo := -5047888374880759082932230164, hi := -4171838044318306212602573575}
noncomputable def tr7 : RBox := {lo := -200316477263320258439541379, hi := 200316477263320258439541379}
noncomputable def t7 : RBox := {lo := -623444570877380431393531089, hi := -222811616350287557294804039}
noncomputable def tr8 : RBox := {lo := -82522924134594386764164681, hi := 82522924134594386764164681}
noncomputable def t8 : RBox := {lo := 514646549230832851099033854, hi := 679692397500129984820338539}
noncomputable def tr9 : RBox := {lo := -30930815277007553323999573, hi := 30930815277007553323999573}
noncomputable def t9 : RBox := {lo := -3884823574057179209898359, hi := 57976806979981576738875190}
noncomputable def tr10 : RBox := {lo := -10634808089414144644373220, hi := 10634808089414144644373220}
noncomputable def t10 : RBox := {lo := -60196468222685075591888461, hi := -38926852043852044570406526}
noncomputable def t11 : RBox := {lo := -1666024019441666465554773939, hi := 1666024019441666465554773939}
noncomputable def t12 : RBox := {lo := -360418283188298954644165192, hi := 360418283188298954644165192}
noncomputable def t13 : RBox := {lo := -73230933690684009964846178, hi := 73230933690684009964846178}
noncomputable def t14 : RBox := {lo := -14024613211358169787693858, hi := 14024613211358169787693858}
noncomputable def t15 : RBox := {lo := -2539737320118086768090961, hi := 2539737320118086768090961}
noncomputable def t16 : RBox := {lo := -436172697025750189852343, hi := 436172697025750189852343}
noncomputable def t17 : RBox := {lo := -71231655286935315009798, hi := 71231655286935315009798}
noncomputable def t18 : RBox := {lo := -11089989111095300851251, hi := 11089989111095300851251}
noncomputable def t19 : RBox := {lo := -1649975540272999228512, hi := 1649975540272999228512}
noncomputable def t20 : RBox := {lo := -235137951616111849218, hi := 235137951616111849218}
noncomputable def t21 : RBox := {lo := -32170839535591669585, hi := 32170839535591669585}
noncomputable def t22 : RBox := {lo := -4235420694999396572, hi := 4235420694999396572}
noncomputable def t23 : RBox := {lo := -537835042776084524, hi := 537835042776084524}
noncomputable def t24 : RBox := {lo := -66036844332233099, hi := 66036844332233099}
noncomputable def t25 : RBox := {lo := -7860187966536990, hi := 7860187966536990}
noncomputable def t26 : RBox := {lo := -909457826982059, hi := 909457826982059}
noncomputable def t27 : RBox := {lo := -102588381853087, hi := 102588381853087}
noncomputable def t28 : RBox := {lo := -11316112539702, hi := 11316112539702}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 29784628149639126598629010425, hi := 29784628149790414422864181641}
noncomputable def t1 : RBox := {lo := 24595058952054498126169733592, hi := 24595058952171246082806590974}
noncomputable def t2 : RBox := {lo := -38015730701079568253815778773, hi := -38015730701011001545589625637}
noncomputable def t3 : RBox := {lo := -20037806668360467128058372022, hi := -20037806668328044576557493437}
noncomputable def tr4 : RBox := {lo := -1452687575038373477846949182, hi := 1452687575038373477846949182}
noncomputable def t4 : RBox := {lo := 19469678309732272350419470641, hi := 22375053459821840507272858523}
noncomputable def tr5 : RBox := {lo := -852272187863596681075941712, hi := 852272187863596681075941712}
noncomputable def t5 : RBox := {lo := 3503854590694609336441173826, hi := 5208398966426159624884366566}
noncomputable def tr6 : RBox := {lo := -438025165280374769114116401, hi := 438025165280374769114116401}
noncomputable def t6 : RBox := {lo := -5330675210627286263616923280, hi := -4454624880065238364984264351}
noncomputable def tr7 : RBox := {lo := -200316477263320258439541379, hi := 200316477263320258439541379}
noncomputable def t7 : RBox := {lo := -670903149397222094402464126, hi := -270270194870236944429087941}
noncomputable def tr8 : RBox := {lo := -82522924134594386764164681, hi := 82522924134594386764164681}
noncomputable def t8 : RBox := {lo := 551856561295574271735811561, hi := 716902409564845542505892615}
noncomputable def tr9 : RBox := {lo := -30930815277007553323999573, hi := 30930815277007553323999573}
noncomputable def t9 : RBox := {lo := 488579973260598836196892, hi := 62350210527293694204117638}
noncomputable def tr10 : RBox := {lo := -10634808089414144644373220, hi := 10634808089414144644373220}
noncomputable def t10 : RBox := {lo := -63337012714785769031102801, hi := -42067396535953876839131941}
noncomputable def t11 : RBox := {lo := -1666024019441666465554773939, hi := 1666024019441666465554773939}
noncomputable def t12 : RBox := {lo := -360418283188298954644165192, hi := 360418283188298954644165192}
noncomputable def t13 : RBox := {lo := -73230933690684009964846178, hi := 73230933690684009964846178}
noncomputable def t14 : RBox := {lo := -14024613211358169787693858, hi := 14024613211358169787693858}
noncomputable def t15 : RBox := {lo := -2539737320118086768090961, hi := 2539737320118086768090961}
noncomputable def t16 : RBox := {lo := -436172697025750189852343, hi := 436172697025750189852343}
noncomputable def t17 : RBox := {lo := -71231655286935315009798, hi := 71231655286935315009798}
noncomputable def t18 : RBox := {lo := -11089989111095300851251, hi := 11089989111095300851251}
noncomputable def t19 : RBox := {lo := -1649975540272999228512, hi := 1649975540272999228512}
noncomputable def t20 : RBox := {lo := -235137951616111849218, hi := 235137951616111849218}
noncomputable def t21 : RBox := {lo := -32170839535591669585, hi := 32170839535591669585}
noncomputable def t22 : RBox := {lo := -4235420694999396572, hi := 4235420694999396572}
noncomputable def t23 : RBox := {lo := -537835042776084524, hi := 537835042776084524}
noncomputable def t24 : RBox := {lo := -66036844332233099, hi := 66036844332233099}
noncomputable def t25 : RBox := {lo := -7860187966536990, hi := 7860187966536990}
noncomputable def t26 : RBox := {lo := -909457826982059, hi := 909457826982059}
noncomputable def t27 : RBox := {lo := -102588381853087, hi := 102588381853087}
noncomputable def t28 : RBox := {lo := -11316112539702, hi := 11316112539702}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 27971407153270454829625746199, hi := 27971407153471271516527398288}
noncomputable def t1 : RBox := {lo := -11487794591575382257746374262, hi := -11487794591498471971859458001}
noncomputable def t2 : RBox := {lo := -8949897570228045358258087122, hi := -8949897570205528032760849549}
noncomputable def t3 : RBox := {lo := 2332454930995156100091170564, hi := 2332454931000473469370845648}
noncomputable def tr4 : RBox := {lo := -1452687575038373477846949182, hi := 1452687575038373477846949182}
noncomputable def t4 : RBox := {lo := 1141836011717962507309072138, hi := 1323421958598810138351083343}
noncomputable def tr5 : RBox := {lo := -852272187863596681075941712, hi := 852272187863596681075941712}
noncomputable def t5 : RBox := {lo := -152031461145230878262689761, hi := -98764449403577515675062956}
noncomputable def tr6 : RBox := {lo := -438025165280374769114116401, hi := 438025165280374769114116401}
noncomputable def t6 : RBox := {lo := -78873255857511860670816097, hi := -65184969442473534571915212}
noncomputable def tr7 : RBox := {lo := -200316477263320258439541379, hi := 200316477263320258439541379}
noncomputable def t7 : RBox := {lo := 1740715752736621541365656, hi := 4870660709979534620261962}
noncomputable def tr8 : RBox := {lo := -82522924134594386764164681, hi := 82522924134594386764164681}
noncomputable def t8 : RBox := {lo := 2010338082932940824605600, hi := 2655048427734882753204448}
noncomputable def tr9 : RBox := {lo := -30930815277007553323999573, hi := 30930815277007553323999573}
noncomputable def t9 : RBox := {lo := -113235951132776517068116, hi := 7587546043080428144333}
noncomputable def tr10 : RBox := {lo := -10634808089414144644373220, hi := 10634808089414144644373220}
noncomputable def t10 : RBox := {lo := -58785613498715894132704, hi := -38014503949074262275787}
noncomputable def t11 : RBox := {lo := -813488290743001203884167, hi := 813488290743001203884167}
noncomputable def t12 : RBox := {lo := -87992744919018299473674, hi := 87992744919018299473674}
noncomputable def t13 : RBox := {lo := -8939322960288575435162, hi := 8939322960288575435162}
noncomputable def t14 : RBox := {lo := -855994458701060167706, hi := 855994458701060167706}
noncomputable def t15 : RBox := {lo := -77506632083681847171, hi := 77506632083681847171}
noncomputable def t16 : RBox := {lo := -6655467178737643278, hi := 6655467178737643278}
noncomputable def t17 : RBox := {lo := -543454401298029442, hi := 543454401298029442}
noncomputable def t18 : RBox := {lo := -42304951137906269, hi := 42304951137906269}
noncomputable def t19 : RBox := {lo := -3147078590913772, hi := 3147078590913772}
noncomputable def t20 : RBox := {lo := -224245025268662, hi := 224245025268662}
noncomputable def t21 : RBox := {lo := -15340251701161, hi := 15340251701161}
noncomputable def t22 : RBox := {lo := -1009802984000, hi := 1009802984000}
noncomputable def t23 : RBox := {lo := -64114933345, hi := 64114933345}
noncomputable def t24 : RBox := {lo := -3936102649, hi := 3936102649}
noncomputable def t25 : RBox := {lo := -234251856, hi := 234251856}
noncomputable def t26 : RBox := {lo := -13551978, hi := 13551978}
noncomputable def t27 : RBox := {lo := -764344, hi := 764344}
noncomputable def t28 : RBox := {lo := -42156, hi := 42156}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 29784628149639126598629010425, hi := 29784628149790414422864181641}
noncomputable def t1 : RBox := {lo := -12297529476085623041403295487, hi := -12297529476027249063084866796}
noncomputable def t2 : RBox := {lo := -9503932675269892063453944694, hi := -9503932675252750386397406409}
noncomputable def t3 : RBox := {lo := 2504725833541005572069686679, hi := 2504725833545058391007296503}
noncomputable def tr4 : RBox := {lo := -1452687575038373477846949182, hi := 1452687575038373477846949182}
noncomputable def t4 : RBox := {lo := 1216854894358267021901216915, hi := 1398440841238865031704553658}
noncomputable def tr5 : RBox := {lo := -852272187863596681075941712, hi := 852272187863596681075941712}
noncomputable def t5 : RBox := {lo := -162762467700817488277636456, hi := -109495455959206541763786682}
noncomputable def tr6 : RBox := {lo := -438025165280374769114116401, hi := 438025165280374769114116401}
noncomputable def t6 : RBox := {lo := -83291800166051347869014427, hi := -69603513751019349452879130}
noncomputable def tr7 : RBox := {lo := -200316477263320258439541379, hi := 200316477263320258439541379}
noncomputable def t7 : RBox := {lo := 2111485897423726128352249, hi := 5241430854665797612519251}
noncomputable def tr8 : RBox := {lo := -82522924134594386764164681, hi := 82522924134594386764164681}
noncomputable def t8 : RBox := {lo := 2155689692560836998968013, hi := 2800400037362677900413644}
noncomputable def tr9 : RBox := {lo := -30930815277007553323999573, hi := 30930815277007553323999573}
noncomputable def t9 : RBox := {lo := -121777754936120496492418, hi := -954257760274607101947}
noncomputable def tr10 : RBox := {lo := -10634808089414144644373220, hi := 10634808089414144644373220}
noncomputable def t10 : RBox := {lo := -61852551479282977569437, hi := -41081441929642457850714}
noncomputable def t11 : RBox := {lo := -813488290743001203884167, hi := 813488290743001203884167}
noncomputable def t12 : RBox := {lo := -87992744919018299473674, hi := 87992744919018299473674}
noncomputable def t13 : RBox := {lo := -8939322960288575435162, hi := 8939322960288575435162}
noncomputable def t14 : RBox := {lo := -855994458701060167706, hi := 855994458701060167706}
noncomputable def t15 : RBox := {lo := -77506632083681847171, hi := 77506632083681847171}
noncomputable def t16 : RBox := {lo := -6655467178737643278, hi := 6655467178737643278}
noncomputable def t17 : RBox := {lo := -543454401298029442, hi := 543454401298029442}
noncomputable def t18 : RBox := {lo := -42304951137906269, hi := 42304951137906269}
noncomputable def t19 : RBox := {lo := -3147078590913772, hi := 3147078590913772}
noncomputable def t20 : RBox := {lo := -224245025268662, hi := 224245025268662}
noncomputable def t21 : RBox := {lo := -15340251701161, hi := 15340251701161}
noncomputable def t22 : RBox := {lo := -1009802984000, hi := 1009802984000}
noncomputable def t23 : RBox := {lo := -64114933345, hi := 64114933345}
noncomputable def t24 : RBox := {lo := -3936102649, hi := 3936102649}
noncomputable def t25 : RBox := {lo := -234251856, hi := 234251856}
noncomputable def t26 : RBox := {lo := -13551978, hi := 13551978}
noncomputable def t27 : RBox := {lo := -764344, hi := 764344}
noncomputable def t28 : RBox := {lo := -42156, hi := 42156}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein37

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein39
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein39
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 27724996064324143733931502505, hi := 27724996064551861453911962360}
noncomputable def t1 : RBox := {lo := -11507375710819762256302248042, hi := -11507375710733089518451868974}
noncomputable def t2 : RBox := {lo := -8819786303213856602507514089, hi := -8819786303188546531640685545}
noncomputable def t3 : RBox := {lo := 2350089288621544521734441584, hi := 2350089288627514946853371101}
noncomputable def tr4 : RBox := {lo := -950984512557742813967069481, hi := 950984512557742813967069481}
noncomputable def t4 : RBox := {lo := 1157105663708280819829289628, hi := 1275978727779178242134228371}
noncomputable def tr5 : RBox := {lo := -557658605426100677627684034, hi := 557658605426100677627684034}
noncomputable def t5 : RBox := {lo := -144524912224341302404564595, hi := -109671249385009582011183563}
noncomputable def tr6 : RBox := {lo := -286484792976969139723090417, hi := 286484792976969139723090417}
noncomputable def t6 : RBox := {lo := -75558472592100375794679700, hi := -66605822811540209037193880}
noncomputable def tr7 : RBox := {lo := -130964293330677630666136863, hi := 130964293330677630666136863}
noncomputable def t7 : RBox := {lo := 2451792599391428338645828, hi := 4498109682687236213344907}
noncomputable def tr8 : RBox := {lo := -53934136505805891769016377, hi := 53934136505805891769016377}
noncomputable def t8 : RBox := {lo := 2093280535918847318897588, hi := 2514640977370931688540136}
noncomputable def tr9 : RBox := {lo := -20209267537129097201365382, hi := 20209267537129097201365382}
noncomputable def t9 : RBox := {lo := -98791229698309799967807, hi := -19848778381347289012264}
noncomputable def tr10 : RBox := {lo := -6946632271962133634215599, hi := 6946632271962133634215599}
noncomputable def t10 : RBox := {lo := -54633278150644329153893, hi := -41065636994463070298464}
noncomputable def t11 : RBox := {lo := -812916126211309011353084, hi := 812916126211309011353084}
noncomputable def t12 : RBox := {lo := -87908302074304336339431, hi := 87908302074304336339431}
noncomputable def t13 : RBox := {lo := -8927686191517795332792, hi := 8927686191517795332792}
noncomputable def t14 : RBox := {lo := -854490483495713626741, hi := 854490483495713626741}
noncomputable def t15 : RBox := {lo := -77323625460143770825, hi := 77323625460143770825}
noncomputable def t16 : RBox := {lo := -6634429492819200158, hi := 6634429492819200158}
noncomputable def t17 : RBox := {lo := -541162686131840994, hi := 541162686131840994}
noncomputable def t18 : RBox := {lo := -42067734326804533, hi := 42067734326804533}
noncomputable def t19 : RBox := {lo := -3123688754100502, hi := 3123688754100502}
noncomputable def t20 : RBox := {lo := -222043209846211, hi := 222043209846211}
noncomputable def t21 : RBox := {lo := -15141964192164, hi := 15141964192164}
noncomputable def t22 : RBox := {lo := -992687705435, hi := 992687705435}
noncomputable def t23 : RBox := {lo := -62696548386, hi := 62696548386}
noncomputable def t24 : RBox := {lo := -3823067150, hi := 3823067150}
noncomputable def t25 : RBox := {lo := -225576575, hi := 225576575}
noncomputable def t26 : RBox := {lo := -12909895, hi := 12909895}
noncomputable def t27 : RBox := {lo := -718457, hi := 718457}
noncomputable def t28 : RBox := {lo := -38986, hi := 38986}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 29769963946646971299750265757, hi := 29769963946807468726307875557}
noncomputable def t1 : RBox := {lo := -12296933026537218292621506128, hi := -12296933026475355477507045445}
noncomputable def t2 : RBox := {lo := -9495604786681813868655921189, hi := -9495604786663657306139193846}
noncomputable def t3 : RBox := {lo := 2504882474170811304292495715, hi := 2504882474175102949903001121}
noncomputable def tr4 : RBox := {lo := -950984512557742813967069481, hi := 950984512557742813967069481}
noncomputable def t4 : RBox := {lo := 1251528494534060489025431933, hi := 1370401558604626812243373675}
noncomputable def tr5 : RBox := {lo := -557658605426100677627684034, hi := 557658605426100677627684034}
noncomputable def t5 : RBox := {lo := -151558159737823685202371908, hi := -116704496898548220211523354}
noncomputable def tr6 : RBox := {lo := -286484792976969139723090417, hi := 286484792976969139723090417}
noncomputable def t6 : RBox := {lo := -81070328091693104131223742, hi := -72117678311141332899686244}
noncomputable def tr7 : RBox := {lo := -130964293330677630666136863, hi := 130964293330677630666136863}
noncomputable def t7 : RBox := {lo := 2567828230349949894627143, hi := 4614145313644640290828928}
noncomputable def tr8 : RBox := {lo := -53934136505805891769016377, hi := 53934136505805891769016377}
noncomputable def t8 : RBox := {lo := 2271153018901614800119361, hi := 2692513460353564877989645}
noncomputable def tr9 : RBox := {lo := -20209267537129097201365382, hi := 20209267537129097201365382}
noncomputable def t9 : RBox := {lo := -98560922649690163797214, hi := -19618471332742369529931}
noncomputable def tr10 : RBox := {lo := -6946632271962133634215599, hi := 6946632271962133634215599}
noncomputable def t10 : RBox := {lo := -58314988478651022560092, hi := -44747347322471246604929}
noncomputable def t11 : RBox := {lo := -812916126211309011353084, hi := 812916126211309011353084}
noncomputable def t12 : RBox := {lo := -87908302074304336339431, hi := 87908302074304336339431}
noncomputable def t13 : RBox := {lo := -8927686191517795332792, hi := 8927686191517795332792}
noncomputable def t14 : RBox := {lo := -854490483495713626741, hi := 854490483495713626741}
noncomputable def t15 : RBox := {lo := -77323625460143770825, hi := 77323625460143770825}
noncomputable def t16 : RBox := {lo := -6634429492819200158, hi := 6634429492819200158}
noncomputable def t17 : RBox := {lo := -541162686131840994, hi := 541162686131840994}
noncomputable def t18 : RBox := {lo := -42067734326804533, hi := 42067734326804533}
noncomputable def t19 : RBox := {lo := -3123688754100502, hi := 3123688754100502}
noncomputable def t20 : RBox := {lo := -222043209846211, hi := 222043209846211}
noncomputable def t21 : RBox := {lo := -15141964192164, hi := 15141964192164}
noncomputable def t22 : RBox := {lo := -992687705435, hi := 992687705435}
noncomputable def t23 : RBox := {lo := -62696548386, hi := 62696548386}
noncomputable def t24 : RBox := {lo := -3823067150, hi := 3823067150}
noncomputable def t25 : RBox := {lo := -225576575, hi := 225576575}
noncomputable def t26 : RBox := {lo := -12909895, hi := 12909895}
noncomputable def t27 : RBox := {lo := -718457, hi := 718457}
noncomputable def t28 : RBox := {lo := -38986, hi := 38986}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 27724996064324143733931502505, hi := 27724996064551861453911962360}
noncomputable def t1 : RBox := {lo := 23014751421466179036903737948, hi := 23014751421639524512604496083}
noncomputable def t2 : RBox := {lo := -35279145212855426410030056353, hi := -35279145212754186126562742182}
noncomputable def t3 : RBox := {lo := -18800714309020119574826968806, hi := -18800714308972356173875532676}
noncomputable def tr4 : RBox := {lo := -950984512557742813967069481, hi := 950984512557742813967069481}
noncomputable def t4 : RBox := {lo := 18513690619332493117268634054, hi := 20415659644466851874147653927}
noncomputable def tr5 : RBox := {lo := -557658605426100677627684034, hi := 557658605426100677627684034}
noncomputable def t5 : RBox := {lo := 3509479980320306624357874030, hi := 4624797191178921676946067036}
noncomputable def tr6 : RBox := {lo := -286484792976969139723090417, hi := 286484792976969139723090417}
noncomputable def t6 : RBox := {lo := -4835742245894424050859500763, hi := -4262772659938573378380408351}
noncomputable def tr7 : RBox := {lo := -130964293330677630666136863, hi := 130964293330677630666136863}
noncomputable def t7 : RBox := {lo := -575758039383966235308148074, hi := -313829452722102827346666063}
noncomputable def tr8 : RBox := {lo := -53934136505805891769016377, hi := 53934136505805891769016377}
noncomputable def t8 : RBox := {lo := 535879817195224913637782713, hi := 643748090206958512266274783}
noncomputable def tr9 : RBox := {lo := -20209267537129097201365382, hi := 20209267537129097201365382}
noncomputable def t9 : RBox := {lo := 10162574531249811974279223, hi := 50581109605534617583516986}
noncomputable def tr10 : RBox := {lo := -6946632271962133634215599, hi := 6946632271962133634215599}
noncomputable def t10 : RBox := {lo := -55944476826259793053586291, hi := -42051212282330183985627719}
noncomputable def t11 : RBox := {lo := -1664852226480760855251115215, hi := 1664852226480760855251115215}
noncomputable def t12 : RBox := {lo := -360072405296350561646305502, hi := 360072405296350561646305502}
noncomputable def t13 : RBox := {lo := -73135605280913779366227181, hi := 73135605280913779366227181}
noncomputable def t14 : RBox := {lo := -13999972081593772060522585, hi := 13999972081593772060522585}
noncomputable def t15 : RBox := {lo := -2533740559077991082380588, hi := 2533740559077991082380588}
noncomputable def t16 : RBox := {lo := -434793971241399101497012, hi := 434793971241399101497012}
noncomputable def t17 : RBox := {lo := -70931275596672662697091, hi := 70931275596672662697091}
noncomputable def t18 : RBox := {lo := -11027804147365847283637, hi := 11027804147365847283637}
noncomputable def t19 : RBox := {lo := -1637712529509843641519, hi := 1637712529509843641519}
noncomputable def t20 : RBox := {lo := -232829180807700478412, hi := 232829180807700478412}
noncomputable def t21 : RBox := {lo := -31755000489523633449, hi := 31755000489523633449}
noncomputable def t22 : RBox := {lo := -4163634013653937202, hi := 4163634013653937202}
noncomputable def t23 : RBox := {lo := -525936767355968363, hi := 525936767355968363}
noncomputable def t24 : RBox := {lo := -64140423352441557, hi := 64140423352441557}
noncomputable def t25 : RBox := {lo := -7569093846066644, hi := 7569093846066644}
noncomputable def t26 : RBox := {lo := -866368337543320, hi := 866368337543320}
noncomputable def t27 : RBox := {lo := -96429547209064, hi := 96429547209064}
noncomputable def t28 : RBox := {lo := -10465115562657, hi := 10465115562657}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 29769963946646971299750265757, hi := 29769963946807468726307875557}
noncomputable def t1 : RBox := {lo := 24593866052950710955014090891, hi := 24593866053074436585243012255}
noncomputable def t2 : RBox := {lo := -37982419146727255474623684755, hi := -37982419146654629224556775387}
noncomputable def t3 : RBox := {lo := -20039059793400823599224008965, hi := -20039059793366490434339965722}
noncomputable def tr4 : RBox := {lo := -950984512557742813967069481, hi := 950984512557742813967069481}
noncomputable def t4 : RBox := {lo := 20024455912544967824406910940, hi := 21926424937674028995893978800}
noncomputable def tr5 : RBox := {lo := -557658605426100677627684034, hi := 557658605426100677627684034}
noncomputable def t5 : RBox := {lo := 3734543900753543046768747349, hi := 4849861111610357926475901041}
noncomputable def tr6 : RBox := {lo := -286484792976969139723090417, hi := 286484792976969139723090417}
noncomputable def t6 : RBox := {lo := -5188500997868358664398319444, hi := -4615531411913045305579919655}
noncomputable def tr7 : RBox := {lo := -130964293330677630666136863, hi := 130964293330677630666136863}
noncomputable def t7 : RBox := {lo := -590610600146513957226102674, hi := -328682013484793586512274350}
noncomputable def tr8 : RBox := {lo := -53934136505805891769016377, hi := 53934136505805891769016377}
noncomputable def t8 : RBox := {lo := 581415172838813388830556472, hi := 689283445850512608765349102}
noncomputable def tr9 : RBox := {lo := -20209267537129097201365382, hi := 20209267537129097201365382}
noncomputable def t9 : RBox := {lo := 10044657322364093199324825, hi := 50463192396641363864173144}
noncomputable def tr10 : RBox := {lo := -6946632271962133634215599, hi := 6946632271962133634215599}
noncomputable def t10 : RBox := {lo := -59714548202138647101533629, hi := -45821283658210556523447973}
noncomputable def t11 : RBox := {lo := -1664852226480760855251115215, hi := 1664852226480760855251115215}
noncomputable def t12 : RBox := {lo := -360072405296350561646305502, hi := 360072405296350561646305502}
noncomputable def t13 : RBox := {lo := -73135605280913779366227181, hi := 73135605280913779366227181}
noncomputable def t14 : RBox := {lo := -13999972081593772060522585, hi := 13999972081593772060522585}
noncomputable def t15 : RBox := {lo := -2533740559077991082380588, hi := 2533740559077991082380588}
noncomputable def t16 : RBox := {lo := -434793971241399101497012, hi := 434793971241399101497012}
noncomputable def t17 : RBox := {lo := -70931275596672662697091, hi := 70931275596672662697091}
noncomputable def t18 : RBox := {lo := -11027804147365847283637, hi := 11027804147365847283637}
noncomputable def t19 : RBox := {lo := -1637712529509843641519, hi := 1637712529509843641519}
noncomputable def t20 : RBox := {lo := -232829180807700478412, hi := 232829180807700478412}
noncomputable def t21 : RBox := {lo := -31755000489523633449, hi := 31755000489523633449}
noncomputable def t22 : RBox := {lo := -4163634013653937202, hi := 4163634013653937202}
noncomputable def t23 : RBox := {lo := -525936767355968363, hi := 525936767355968363}
noncomputable def t24 : RBox := {lo := -64140423352441557, hi := 64140423352441557}
noncomputable def t25 : RBox := {lo := -7569093846066644, hi := 7569093846066644}
noncomputable def t26 : RBox := {lo := -866368337543320, hi := 866368337543320}
noncomputable def t27 : RBox := {lo := -96429547209064, hi := 96429547209064}
noncomputable def t28 : RBox := {lo := -10465115562657, hi := 10465115562657}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein39

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein4
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein4
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 80884657456589348145581269305, hi := 80884657456766786584480747264}
noncomputable def t1 : RBox := {lo := 139791813805479798323135149852, hi := 139791813805696487588269988516}
noncomputable def t2 : RBox := {lo := -96730123187839454795632234941, hi := -96730123187630680120214921277}
noncomputable def t3 : RBox := {lo := -76838708357975737248590615823, hi := -76838708357804074682373010337}
noncomputable def t4 : RBox := {lo := 192093014099630178287472623275, hi := 192093014099758333454559124584}
noncomputable def t5 : RBox := {lo := -75935647850081962873397052894, hi := -75935647849991502023692710835}
noncomputable def t6 : RBox := {lo := -154901791904529157584222715891, hi := -154901791904467883308057443095}
noncomputable def t7 : RBox := {lo := 85711559156684269301292983627, hi := 85711559156723978482406965676}
noncomputable def t8 : RBox := {lo := 66050726204208501856712150694, hi := 66050726204232916053367003078}
noncomputable def t9 : RBox := {lo := -39632702510643693101740406477, hi := -39632702510629558378891943700}
noncomputable def t10 : RBox := {lo := -17348403510348261431316165212, hi := -17348403510340593538146314596}
noncomputable def t11 : RBox := {lo := 11664924372964301880758280875, hi := 11664924372968191766583187301}
noncomputable def t12 : RBox := {lo := 2883461159386868971786162885, hi := 2883461159388714397192254109}
noncomputable def t13 : RBox := {lo := -2457858900531999868684092220, hi := -2457858900531179562673909517}
noncomputable def t14 : RBox := {lo := -264339825433392761687391741, hi := -264339825433049819853358042}
noncomputable def t15 : RBox := {lo := 389543758987429555518430093, hi := 389543758987564891016704021}
noncomputable def t16 : RBox := {lo := -4700502752403218149917290, hi := -4700502752352570853054839}
noncomputable def t17 : RBox := {lo := -46835610325913807725919159, hi := -46835610325895604597978284}
noncomputable def t18 : RBox := {lo := -26390367558920437394309086425, hi := 26390367558920437394309086425}
noncomputable def t19 : RBox := {lo := -10630176914062335878967891547, hi := 10630176914062335878967891547}
noncomputable def t20 : RBox := {lo := -4170725355037302657130575501, hi := 4170725355037302657130575501}
noncomputable def t21 : RBox := {lo := -1597009396858088585591364134, hi := 1597009396858088585591364134}
noncomputable def t22 : RBox := {lo := -597753179407336111151532935, hi := 597753179407336111151532935}
noncomputable def t23 : RBox := {lo := -218976203799358635786654501, hi := 218976203799358635786654501}
noncomputable def t24 : RBox := {lo := -78583460860525641873577874, hi := 78583460860525641873577874}
noncomputable def t25 : RBox := {lo := -27643541892856090644505557, hi := 27643541892856090644505557}
noncomputable def t26 : RBox := {lo := -9535506295045417796923251, hi := 9535506295045417796923251}
noncomputable def t27 : RBox := {lo := -3225929251695361699015075, hi := 3225929251695361699015075}
noncomputable def t28 : RBox := {lo := -1070388235927703327726843, hi := 1070388235927703327726843}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 72075694851031639684590459061, hi := 72075694851181594356524528502}
noncomputable def t1 : RBox := {lo := 131738893599512214554906166970, hi := 131738893599699422297688703937}
noncomputable def t2 : RBox := {lo := -73047029906560067248096696190, hi := -73047029906373434933740155612}
noncomputable def t3 : RBox := {lo := -71895139079214397236399512025, hi := -71895139079053338473133000036}
noncomputable def t4 : RBox := {lo := 166384699078015473285066920876, hi := 166384699078143053822686673287}
noncomputable def t5 : RBox := {lo := -66200652916064566940345961954, hi := -66200652915968935637889645275}
noncomputable def t6 : RBox := {lo := -149606308194523224131311468005, hi := -149606308194455105627866921045}
noncomputable def t7 : RBox := {lo := 81216271104656410704724829831, hi := 81216271104702178116952657953}
noncomputable def t8 : RBox := {lo := 66836946559144755560511457224, hi := 66836946559173556844488036347}
noncomputable def t9 : RBox := {lo := -39189942941445416069518200784, hi := -39189942941428506754236754516}
noncomputable def t10 : RBox := {lo := -17785860130578284484297874047, hi := -17785860130569037475476938317}
noncomputable def t11 : RBox := {lo := 11752380565555018796193827282, hi := 11752380565559730893105680066}
noncomputable def t12 : RBox := {lo := 2977533766560135599220349578, hi := 2977533766562376655770730103}
noncomputable def t13 : RBox := {lo := -2502411808338570390213452831, hi := -2502411808337572869153773733}
noncomputable def t14 : RBox := {lo := -276094401229282325792702664, hi := -276094401228864994485053695}
noncomputable def t15 : RBox := {lo := 400000374370895666518958182, hi := 400000374371060403097449198}
noncomputable def t16 : RBox := {lo := -4519450006996434933695199, hi := -4519450006934811458951484}
noncomputable def t17 : RBox := {lo := -48405561176769681371654401, hi := -48405561176747595112130946}
noncomputable def t18 : RBox := {lo := -26390367558920437394309086425, hi := 26390367558920437394309086425}
noncomputable def t19 : RBox := {lo := -10630176914062335878967891547, hi := 10630176914062335878967891547}
noncomputable def t20 : RBox := {lo := -4170725355037302657130575501, hi := 4170725355037302657130575501}
noncomputable def t21 : RBox := {lo := -1597009396858088585591364134, hi := 1597009396858088585591364134}
noncomputable def t22 : RBox := {lo := -597753179407336111151532935, hi := 597753179407336111151532935}
noncomputable def t23 : RBox := {lo := -218976203799358635786654501, hi := 218976203799358635786654501}
noncomputable def t24 : RBox := {lo := -78583460860525641873577874, hi := 78583460860525641873577874}
noncomputable def t25 : RBox := {lo := -27643541892856090644505557, hi := 27643541892856090644505557}
noncomputable def t26 : RBox := {lo := -9535506295045417796923251, hi := 9535506295045417796923251}
noncomputable def t27 : RBox := {lo := -3225929251695361699015075, hi := 3225929251695361699015075}
noncomputable def t28 : RBox := {lo := -1070388235927703327726843, hi := 1070388235927703327726843}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 80884657456589348145581269305, hi := 80884657456766786584480747264}
noncomputable def t1 : RBox := {lo := -46597271268565495862756662839, hi := -46597271268493266107711716617}
noncomputable def t2 : RBox := {lo := -10747791465315494977292470549, hi := -10747791465292297791134991253}
noncomputable def t3 : RBox := {lo := 2845878087326076840087889271, hi := 2845878087332434712910763549}
noncomputable def t4 : RBox := {lo := 2371518692588026892437933620, hi := 2371518692589609054994557094}
noncomputable def t5 : RBox := {lo := 312492377983504123554290991, hi := 312492377983876390425502276}
noncomputable def t6 : RBox := {lo := -212485311254498158551745838, hi := -212485311254414106046718028}
noncomputable def t7 : RBox := {lo := -39191385073947863960862811, hi := -39191385073929707042200724}
noncomputable def t8 : RBox := {lo := 10067173632709724410411850, hi := 10067173632713445519488951}
noncomputable def t9 : RBox := {lo := 2013549891308721149158763, hi := 2013549891309439267476524}
noncomputable def t10 : RBox := {lo := -293796736783828031487683, hi := -293796736783698175043545}
noncomputable def t11 : RBox := {lo := -65848839511638310367002, hi := -65848839511616351847664}
noncomputable def t12 : RBox := {lo := 5425740880712758277562, hi := 5425740880716230771040}
noncomputable def t13 : RBox := {lo := 1541631714860275842896, hi := 1541631714860790359723}
noncomputable def t14 : RBox := {lo := -55266890802217777638, hi := -55266890802146077018}
noncomputable def t15 : RBox := {lo := -27147974336133399640, hi := -27147974336123967875}
noncomputable def t16 : RBox := {lo := -109195372915935181, hi := -109195372914758614}
noncomputable def t17 : RBox := {lo := 362672690183112163, hi := 362672690183253120}
noncomputable def t18 : RBox := {lo := -68118151487131175952, hi := 68118151487131175952}
noncomputable def t19 : RBox := {lo := -9146114894009762331, hi := 9146114894009762331}
noncomputable def t20 : RBox := {lo := -1196152349953484451, hi := 1196152349953484451}
noncomputable def t21 : RBox := {lo := -152672607307377610, hi := 152672607307377610}
noncomputable def t22 : RBox := {lo := -19048215288304101, hi := 19048215288304101}
noncomputable def t23 : RBox := {lo := -2325991182024511, hi := 2325991182024511}
noncomputable def t24 : RBox := {lo := -278240944058669, hi := 278240944058669}
noncomputable def t25 : RBox := {lo := -32625886368317, hi := 32625886368317}
noncomputable def t26 : RBox := {lo := -3751380654625, hi := 3751380654625}
noncomputable def t27 : RBox := {lo := -423039539925, hi := 423039539925}
noncomputable def t28 : RBox := {lo := -46789262002, hi := 46789262002}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 72075694851031639684590459061, hi := 72075694851181594356524528502}
noncomputable def t1 : RBox := {lo := -43912964533233140765896234646, hi := -43912964533170738184968722323}
noncomputable def t2 : RBox := {lo := -8116336656284451916455188466, hi := -8116336656263714992637795068}
noncomputable def t3 : RBox := {lo := 2662782928853827350856777779, hi := 2662782928859792490237018964}
noncomputable def t4 : RBox := {lo := 2054132087382907077593418776, hi := 2054132087384482145959094732}
noncomputable def t5 : RBox := {lo := 272430670436086154888434754, hi := 272430670436479699342987498}
noncomputable def t6 : RBox := {lo := -205221273243516082484652220, hi := -205221273243422641464838026}
noncomputable def t7 : RBox := {lo := -37135926431048092417445203, hi := -37135926431027165388534444}
noncomputable def t8 : RBox := {lo := 10187006029438310556395588, hi := 10187006029442700326853839}
noncomputable def t9 : RBox := {lo := 1991055374761393423473899, hi := 1991055374762252505691115}
noncomputable def t10 : RBox := {lo := -301205103059802612818132, hi := -301205103059646013911784}
noncomputable def t11 : RBox := {lo := -66342532278614545508001, hi := -66342532278587945583012}
noncomputable def t12 : RBox := {lo := 5602755087695784855177, hi := 5602755087700001798452}
noncomputable def t13 : RBox := {lo := 1569576433594430281162, hi := 1569576433595055951783}
noncomputable def t14 : RBox := {lo := -57724480595479988642, hi := -57724480595392735032}
noncomputable def t15 : RBox := {lo := -27876713841065413770, hi := -27876713841053932994}
noncomputable def t16 : RBox := {lo := -104989413874205075, hi := -104989413872773525}
noncomputable def t17 : RBox := {lo := 374829642864455693, hi := 374829642864626719}
noncomputable def t18 : RBox := {lo := -68118151487131175952, hi := 68118151487131175952}
noncomputable def t19 : RBox := {lo := -9146114894009762331, hi := 9146114894009762331}
noncomputable def t20 : RBox := {lo := -1196152349953484451, hi := 1196152349953484451}
noncomputable def t21 : RBox := {lo := -152672607307377610, hi := 152672607307377610}
noncomputable def t22 : RBox := {lo := -19048215288304101, hi := 19048215288304101}
noncomputable def t23 : RBox := {lo := -2325991182024511, hi := 2325991182024511}
noncomputable def t24 : RBox := {lo := -278240944058669, hi := 278240944058669}
noncomputable def t25 : RBox := {lo := -32625886368317, hi := 32625886368317}
noncomputable def t26 : RBox := {lo := -3751380654625, hi := 3751380654625}
noncomputable def t27 : RBox := {lo := -423039539925, hi := 423039539925}
noncomputable def t28 : RBox := {lo := -46789262002, hi := 46789262002}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein4

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein40
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein40
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 51527189501890079450888269406, hi := 51527189502139728089012543348}
noncomputable def t1 : RBox := {lo := 163257349005113162391136791969, hi := 163257349005397066694763899676}
noncomputable def tr2 : RBox := {lo := -1378005254342885432796058460, hi := 1378005254342885432796058460}
noncomputable def t2 : RBox := {lo := 83543377372653557933545260267, hi := 89744401017444835140922174437}
noncomputable def tr3 : RBox := {lo := -1127662331737765183970897290, hi := 1127662331737765183970897290}
noncomputable def t3 : RBox := {lo := -158882124292789256973025315895, hi := -151270403553383759186317313350}
noncomputable def tr4 : RBox := {lo := -770206922867263530745282246, hi := 770206922867263530745282246}
noncomputable def t4 : RBox := {lo := -128354913863081125238050050180, hi := -120556568768946041507644431813}
noncomputable def tr5 : RBox := {lo := -451541240469518315478157760, hi := 451541240469518315478157760}
noncomputable def t5 : RBox := {lo := 58600097061403100437198366477, hi := 65457879651086942964199521971}
noncomputable def tr6 : RBox := {lo := -231919502450331624380412515, hi := 231919502450331624380412515}
noncomputable def t6 : RBox := {lo := 59211466313684077033197628956, hi := 64494882478904417476703817609}
noncomputable def tr7 : RBox := {lo := -105999991106160182956535889, hi := 105999991106160182956535889}
noncomputable def t7 : RBox := {lo := -15834476240752524456905481979, hi := -12212257794662248874294000011}
noncomputable def tr8 : RBox := {lo := -43645893453395484376071552, hi := 43645893453395484376071552}
noncomputable def t8 : RBox := {lo := -18200868006310246800158692147, hi := -15963674983277721121686340352}
noncomputable def tr9 : RBox := {lo := -16351797364128125134540904, hi := 16351797364128125134540904}
noncomputable def t9 : RBox := {lo := 1426806523037837882125503753, hi := 2684042568031663925593167247}
noncomputable def tr10 : RBox := {lo := -5619945822412676134103778, hi := 5619945822412676134103778}
noncomputable def t10 : RBox := {lo := 2744767027786655953900195155, hi := 3392915818544113390712227322}
noncomputable def tr11 : RBox := {lo := -1784145647367326687478989, hi := 1784145647367326687478989}
noncomputable def t11 : RBox := {lo := -367177817251386361556666683, hi := -58529331905413898135406720}
noncomputable def t12 : RBox := {lo := -46701938752094289344693015302, hi := 46701938752094289344693015302}
noncomputable def t13 : RBox := {lo := -14226944918381974251029064191, hi := 14226944918381974251029064191}
noncomputable def t14 : RBox := {lo := -4084415447830513492880711507, hi := 4084415447830513492880711507}
noncomputable def t15 : RBox := {lo := -1108565585779813984855987127, hi := 1108565585779813984855987127}
noncomputable def t16 : RBox := {lo := -285264936549415184266627703, hi := 285264936549415184266627703}
noncomputable def t17 : RBox := {lo := -69779472687187080016182321, hi := 69779472687187080016182321}
noncomputable def t18 : RBox := {lo := -16264874903222436903988511, hi := 16264874903222436903988511}
noncomputable def t19 : RBox := {lo := -3620774099258225813167868, hi := 3620774099258225813167868}
noncomputable def t20 : RBox := {lo := -771458127210527778096725, hi := 771458127210527778096725}
noncomputable def t21 : RBox := {lo := -157645020874272310770310, hi := 157645020874272310770310}
noncomputable def t22 : RBox := {lo := -30958614408405690714176, hi := 30958614408405690714176}
noncomputable def t23 : RBox := {lo := -5854476527190135979518, hi := 5854476527190135979518}
noncomputable def t24 : RBox := {lo := -1068277418013106576834, hi := 1068277418013106576834}
noncomputable def t25 : RBox := {lo := -188487704728201524407, hi := 188487704728201524407}
noncomputable def t26 : RBox := {lo := -32228882231906787482, hi := 32228882231906787482}
noncomputable def t27 : RBox := {lo := -5352951031644319619, hi := 5352951031644319619}
noncomputable def t28 : RBox := {lo := -865811656978999856, hi := 865811656978999856}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 55542678676135530126746154943, hi := 55542678676303547981879035176}
noncomputable def t1 : RBox := {lo := 176294512741228386695047530922, hi := 176294512741422523645577181080}
noncomputable def tr2 : RBox := {lo := -1378005254342885432796058460, hi := 1378005254342885432796058460}
noncomputable def t2 : RBox := {lo := 91224876236734049914703070335, hi := 97425899881447900859689773634}
noncomputable def tr3 : RBox := {lo := -1127662331737765183970897290, hi := 1127662331737765183970897290}
noncomputable def t3 : RBox := {lo := -170514417887930876063912793341, hi := -162902697148579824231517608900}
noncomputable def tr4 : RBox := {lo := -770206922867263530745282246, hi := 770206922867263530745282246}
noncomputable def t4 : RBox := {lo := -138962324581811896435280419470, hi := -131163979487709010165925685600}
noncomputable def tr5 : RBox := {lo := -451541240469518315478157760, hi := 451541240469518315478157760}
noncomputable def t5 : RBox := {lo := 62733695221372301084137056469, hi := 69591477811039733933411734255}
noncomputable def tr6 : RBox := {lo := -231919502450331624380412515, hi := 231919502450331624380412515}
noncomputable def t6 : RBox := {lo := 64406523241659875117285998811, hi := 69689939406872867821585394830}
noncomputable def tr7 : RBox := {lo := -105999991106160182956535889, hi := 105999991106160182956535889}
noncomputable def t7 : RBox := {lo := -16572847711492542502252919739, hi := -12950629265405201787764488114}
noncomputable def tr8 : RBox := {lo := -43645893453395484376071552, hi := 43645893453395484376071552}
noncomputable def t8 : RBox := {lo := -19621010918030115925218891941, hi := -17383817894998648781765411563}
noncomputable def tr9 : RBox := {lo := -16351797364128125134540904, hi := 16351797364128125134540904}
noncomputable def t9 : RBox := {lo := 1488133253270539957355761609, hi := 2745369298264017799839076596}
noncomputable def tr10 : RBox := {lo := -5619945822412676134103778, hi := 5619945822412676134103778}
noncomputable def t10 : RBox := {lo := 2997976234318846561036298146, hi := 3646125025076198668351286782}
noncomputable def tr11 : RBox := {lo := -1784145647367326687478989, hi := 1784145647367326687478989}
noncomputable def t11 : RBox := {lo := -365892306114699728667126851, hi := -57243820768756769616437610}
noncomputable def t12 : RBox := {lo := -46701938752094289344693015302, hi := 46701938752094289344693015302}
noncomputable def t13 : RBox := {lo := -14226944918381974251029064191, hi := 14226944918381974251029064191}
noncomputable def t14 : RBox := {lo := -4084415447830513492880711507, hi := 4084415447830513492880711507}
noncomputable def t15 : RBox := {lo := -1108565585779813984855987127, hi := 1108565585779813984855987127}
noncomputable def t16 : RBox := {lo := -285264936549415184266627703, hi := 285264936549415184266627703}
noncomputable def t17 : RBox := {lo := -69779472687187080016182321, hi := 69779472687187080016182321}
noncomputable def t18 : RBox := {lo := -16264874903222436903988511, hi := 16264874903222436903988511}
noncomputable def t19 : RBox := {lo := -3620774099258225813167868, hi := 3620774099258225813167868}
noncomputable def t20 : RBox := {lo := -771458127210527778096725, hi := 771458127210527778096725}
noncomputable def t21 : RBox := {lo := -157645020874272310770310, hi := 157645020874272310770310}
noncomputable def t22 : RBox := {lo := -30958614408405690714176, hi := 30958614408405690714176}
noncomputable def t23 : RBox := {lo := -5854476527190135979518, hi := 5854476527190135979518}
noncomputable def t24 : RBox := {lo := -1068277418013106576834, hi := 1068277418013106576834}
noncomputable def t25 : RBox := {lo := -188487704728201524407, hi := 188487704728201524407}
noncomputable def t26 : RBox := {lo := -32228882231906787482, hi := 32228882231906787482}
noncomputable def t27 : RBox := {lo := -5352951031644319619, hi := 5352951031644319619}
noncomputable def t28 : RBox := {lo := -865811656978999856, hi := 865811656978999856}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 51527189501890079450888269406, hi := 51527189502139728089012543348}
noncomputable def t1 : RBox := {lo := -54419116335132355564921299892, hi := -54419116335037720797045597323}
noncomputable def tr2 : RBox := {lo := -1378005254342885432796058460, hi := 1378005254342885432796058460}
noncomputable def t2 : RBox := {lo := 9282597485850395325949473363, hi := 9971600113049426126769130493}
noncomputable def tr3 : RBox := {lo := -1127662331737765183970897290, hi := 1127662331737765183970897290}
noncomputable def t3 : RBox := {lo := 5602607539014213303196937531, hi := 5884523121955157665667604293}
noncomputable def tr4 : RBox := {lo := -770206922867263530745282246, hi := 770206922867263530745282246}
noncomputable def t4 : RBox := {lo := -1584628566210878089358642595, hi := -1488352700851185697625239898}
noncomputable def tr5 : RBox := {lo := -451541240469518315478157760, hi := 451541240469518315478157760}
noncomputable def t5 : RBox := {lo := -269373990333691123309463054, hi := -241152662804127985338264882}
noncomputable def tr6 : RBox := {lo := -231919502450331624380412515, hi := 231919502450331624380412515}
noncomputable def t6 : RBox := {lo := 81222861884340297713576994, hi := 88470346335945702985876294}
noncomputable def tr7 : RBox := {lo := -105999991106160182956535889, hi := 105999991106160182956535889}
noncomputable def t7 : RBox := {lo := 5584022768478394547002286, hi := 7240272629516472088205525}
noncomputable def tr8 : RBox := {lo := -43645893453395484376071552, hi := 43645893453395484376071552}
noncomputable def t8 : RBox := {lo := -2774099680888621673549565, hi := -2433116138283450864454555}
noncomputable def tr9 : RBox := {lo := -16351797364128125134540904, hi := 16351797364128125134540904}
noncomputable def t9 : RBox := {lo := -136363489713542850459441, hi := -72489281259860685979043}
noncomputable def tr10 : RBox := {lo := -5619945822412676134103778, hi := 5619945822412676134103778}
noncomputable def t10 : RBox := {lo := 46482870629251231246933, hi := 57459327313656681581606}
noncomputable def tr11 : RBox := {lo := -1784145647367326687478989, hi := 1784145647367326687478989}
noncomputable def t11 : RBox := {lo := 330399791728981569743, hi := 2072729525486665659349}
noncomputable def t12 : RBox := {lo := -87877937065627773063601, hi := 87877937065627773063601}
noncomputable def t13 : RBox := {lo := -8923502275499992317134, hi := 8923502275499992317134}
noncomputable def t14 : RBox := {lo := -853949805618751343127, hi := 853949805618751343127}
noncomputable def t15 : RBox := {lo := -77257841714342004228, hi := 77257841714342004228}
noncomputable def t16 : RBox := {lo := -6626867968629136335, hi := 6626867968629136335}
noncomputable def t17 : RBox := {lo := -540339047637620529, hi := 540339047637620529}
noncomputable def t18 : RBox := {lo := -41982485090566382, hi := 41982485090566382}
noncomputable def t19 : RBox := {lo := -3115283610497797, hi := 3115283610497797}
noncomputable def t20 : RBox := {lo := -221252030090899, hi := 221252030090899}
noncomputable def t21 : RBox := {lo := -15070716811844, hi := 15070716811844}
noncomputable def t22 : RBox := {lo := -986538211079, hi := 986538211079}
noncomputable def t23 : RBox := {lo := -62186943337, hi := 62186943337}
noncomputable def t24 : RBox := {lo := -3782456437, hi := 3782456437}
noncomputable def t25 : RBox := {lo := -222459860, hi := 222459860}
noncomputable def t26 : RBox := {lo := -12679223, hi := 12679223}
noncomputable def t27 : RBox := {lo := -701972, hi := 701972}
noncomputable def t28 : RBox := {lo := -37847, hi := 37847}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 55542678676135530126746154943, hi := 55542678676303547981879035176}
noncomputable def t1 : RBox := {lo := -58764837580474174548525727027, hi := -58764837580409462231682510307}
noncomputable def tr2 : RBox := {lo := -1378005254342885432796058460, hi := 1378005254342885432796058460}
noncomputable def t2 : RBox := {lo := 10136097359637116657189230037, hi := 10825099986827544539965530404}
noncomputable def tr3 : RBox := {lo := -1127662331737765183970897290, hi := 1127662331737765183970897290}
noncomputable def t3 : RBox := {lo := 6033433227725178675241392922, hi := 6315348810664106520885659013}
noncomputable def tr4 : RBox := {lo := -770206922867263530745282246, hi := 770206922867263530745282246}
noncomputable def t4 : RBox := {lo := -1715584254096443165867659500, hi := -1619308388737148273653403525}
noncomputable def tr5 : RBox := {lo := -451541240469518315478157760, hi := 451541240469518315478157760}
noncomputable def t5 : RBox := {lo := -286384682349957752812393969, hi := -258163354820462144379164841}
noncomputable def tr6 : RBox := {lo := -231919502450331624380412515, hi := 231919502450331624380412515}
noncomputable def t6 : RBox := {lo := 88349140249190500846757200, hi := 95596624700785826915755000}
noncomputable def tr7 : RBox := {lo := -105999991106160182956535889, hi := 105999991106160182956535889}
noncomputable def t7 : RBox := {lo := 5921641182169731041501823, hi := 7577891043206466621972072}
noncomputable def tr8 : RBox := {lo := -43645893453395484376071552, hi := 43645893453395484376071552}
noncomputable def t8 : RBox := {lo := -2990551885083084274534201, hi := -2649568342478074802890628}
noncomputable def tr9 : RBox := {lo := -16351797364128125134540904, hi := 16351797364128125134540904}
noncomputable def t9 : RBox := {lo := -139479210398009337999242, hi := -75605001944344863961579}
noncomputable def tr10 : RBox := {lo := -5619945822412676134103778, hi := 5619945822412676134103778}
noncomputable def t10 : RBox := {lo := 50770990775776838914059, hi := 61747447460180505484450}
noncomputable def tr11 : RBox := {lo := -1784145647367326687478989, hi := 1784145647367326687478989}
noncomputable def t11 : RBox := {lo := 323143043736313737271, hi := 2065472777493831273842}
noncomputable def t12 : RBox := {lo := -87877937065627773063601, hi := 87877937065627773063601}
noncomputable def t13 : RBox := {lo := -8923502275499992317134, hi := 8923502275499992317134}
noncomputable def t14 : RBox := {lo := -853949805618751343127, hi := 853949805618751343127}
noncomputable def t15 : RBox := {lo := -77257841714342004228, hi := 77257841714342004228}
noncomputable def t16 : RBox := {lo := -6626867968629136335, hi := 6626867968629136335}
noncomputable def t17 : RBox := {lo := -540339047637620529, hi := 540339047637620529}
noncomputable def t18 : RBox := {lo := -41982485090566382, hi := 41982485090566382}
noncomputable def t19 : RBox := {lo := -3115283610497797, hi := 3115283610497797}
noncomputable def t20 : RBox := {lo := -221252030090899, hi := 221252030090899}
noncomputable def t21 : RBox := {lo := -15070716811844, hi := 15070716811844}
noncomputable def t22 : RBox := {lo := -986538211079, hi := 986538211079}
noncomputable def t23 : RBox := {lo := -62186943337, hi := 62186943337}
noncomputable def t24 : RBox := {lo := -3782456437, hi := 3782456437}
noncomputable def t25 : RBox := {lo := -222459860, hi := 222459860}
noncomputable def t26 : RBox := {lo := -12679223, hi := 12679223}
noncomputable def t27 : RBox := {lo := -701972, hi := 701972}
noncomputable def t28 : RBox := {lo := -37847, hi := 37847}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein40

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein7
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 538463161189387922590478174717, hi := 538463161189561145459590916087}
noncomputable def t1 : RBox := {lo := -23752717039540118050992698029, hi := -23752717039405872258168669887}
noncomputable def t2 : RBox := {lo := -396436122938674150508555192975, hi := -396436122938594838582877136377}
noncomputable def t3 : RBox := {lo := -10421916090458033712797476826, hi := -10421916090420155320701567466}
noncomputable def t4 : RBox := {lo := 127254610086394278304183695825, hi := 127254610086409523946588160539}
noncomputable def t5 : RBox := {lo := 8047126556900597995820213482, hi := 8047126556905944680807851369}
noncomputable def t6 : RBox := {lo := -23715456158654664197656117590, hi := -23715456158652980073814349199}
noncomputable def t7 : RBox := {lo := -1640440314645581567618236740, hi := -1640440314645090293008916267}
noncomputable def t8 : RBox := {lo := 2955636065841791176767972524, hi := 2955636065841928173808456568}
noncomputable def t9 : RBox := {lo := 158594978607394331443451750, hi := 158594978607431942110347419}
noncomputable def t10 : RBox := {lo := -265037200460604883906082275, hi := -265037200460594517695802176}
noncomputable def t11 : RBox := {lo := -6632127038445349791072783, hi := -6632127038442470795669236}
noncomputable def t12 : RBox := {lo := 17702241063417713968262295, hi := 17702241063418511783664434}
noncomputable def t13 : RBox := {lo := -182214370858058666187002, hi := -182214370857841339584621}
noncomputable def t14 : RBox := {lo := -204281774361712333952676764, hi := 204281774361712333952676764}
noncomputable def t15 : RBox := {lo := -52937841163001576803968807, hi := 52937841163001576803968807}
noncomputable def t16 : RBox := {lo := -13154196706614470209797439, hi := 13154196706614470209797439}
noncomputable def t17 : RBox := {lo := -3139490217511196715330409, hi := 3139490217511196715330409}
noncomputable def t18 : RBox := {lo := -721027148307673611577041, hi := 721027148307673611577041}
noncomputable def t19 : RBox := {lo := -159653917264451567983550, hi := 159653917264451567983550}
noncomputable def t20 : RBox := {lo := -34150320816868495224516, hi := 34150320816868495224516}
noncomputable def t21 : RBox := {lo := -7070434194851407944553, hi := 7070434194851407944553}
noncomputable def t22 : RBox := {lo := -1419603453451501127661, hi := 1419603453451501127661}
noncomputable def t23 : RBox := {lo := -276927823249205454678, hi := 276927823249205454678}
noncomputable def t24 : RBox := {lo := -52580065247005273152, hi := 52580065247005273152}
noncomputable def t25 : RBox := {lo := -9733461848536277803, hi := 9733461848536277803}
noncomputable def t26 : RBox := {lo := -1759524875452051454, hi := 1759524875452051454}
noncomputable def t27 : RBox := {lo := -311059105492441427, hi := 311059105492441427}
noncomputable def t28 : RBox := {lo := -53850542623120176, hi := 53850542623120176}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 534397849612598033175569983629, hi := 534397849612740502416964706407}
noncomputable def t1 : RBox := {lo := -25206674455061033616328481260, hi := -25206674454950471840307357829}
noncomputable def t2 : RBox := {lo := -395441560120170911722892618580, hi := -395441560120105423569434556194}
noncomputable def t3 : RBox := {lo := -8292881632020878816502487879, hi := -8292881631989456306789152353}
noncomputable def t4 : RBox := {lo := 127481792154820913948040400561, hi := 127481792154833666014589476393}
noncomputable def t5 : RBox := {lo := 7210939132368625279973923679, hi := 7210939132373161594157593046}
noncomputable def t6 : RBox := {lo := -23851722930667312919853367789, hi := -23851722930665850142689918544}
noncomputable def t7 : RBox := {lo := -1480229689536772614147927299, hi := -1480229689536330337509699582}
noncomputable def t8 : RBox := {lo := 2981934416350600270529350552, hi := 2981934416350729795404338452}
noncomputable def t9 : RBox := {lo := 139627364117288562052529354, hi := 139627364117326235919474259}
noncomputable def t10 : RBox := {lo := -267987290678848865712313366, hi := -267987290678837868494783274}
noncomputable def t11 : RBox := {lo := -5050321972106187209695201, hi := -5050321972102982449182171}
noncomputable def t12 : RBox := {lo := 17924354677857427064879618, hi := 17924354677858346631351808}
noncomputable def t13 : RBox := {lo := -283370206079940984826797, hi := -283370206079684794520087}
noncomputable def t14 : RBox := {lo := -204281774361712333952676764, hi := 204281774361712333952676764}
noncomputable def t15 : RBox := {lo := -52937841163001576803968807, hi := 52937841163001576803968807}
noncomputable def t16 : RBox := {lo := -13154196706614470209797439, hi := 13154196706614470209797439}
noncomputable def t17 : RBox := {lo := -3139490217511196715330409, hi := 3139490217511196715330409}
noncomputable def t18 : RBox := {lo := -721027148307673611577041, hi := 721027148307673611577041}
noncomputable def t19 : RBox := {lo := -159653917264451567983550, hi := 159653917264451567983550}
noncomputable def t20 : RBox := {lo := -34150320816868495224516, hi := 34150320816868495224516}
noncomputable def t21 : RBox := {lo := -7070434194851407944553, hi := 7070434194851407944553}
noncomputable def t22 : RBox := {lo := -1419603453451501127661, hi := 1419603453451501127661}
noncomputable def t23 : RBox := {lo := -276927823249205454678, hi := 276927823249205454678}
noncomputable def t24 : RBox := {lo := -52580065247005273152, hi := 52580065247005273152}
noncomputable def t25 : RBox := {lo := -9733461848536277803, hi := 9733461848536277803}
noncomputable def t26 : RBox := {lo := -1759524875452051454, hi := 1759524875452051454}
noncomputable def t27 : RBox := {lo := -311059105492441427, hi := 311059105492441427}
noncomputable def t28 : RBox := {lo := -53850542623120176, hi := 53850542623120176}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 538463161189387922590478174717, hi := 538463161189561145459590916087}
noncomputable def t1 : RBox := {lo := 35629075559108808387253004830, hi := 35629075559310177076489047044}
noncomputable def t2 : RBox := {lo := -891981276612016838644249184194, hi := -891981276611838386811473556848}
noncomputable def t3 : RBox := {lo := 35173966805168024207367790197, hi := 35173966805295863780691484288}
noncomputable def t4 : RBox := {lo := 644226463562371033914929960114, hi := 644226463562448214979602562729}
noncomputable def t5 : RBox := {lo := -61107867291504517419884621334, hi := -61107867291463916030759746128}
noncomputable def t6 : RBox := {lo := -270133867807175784376426714424, hi := -270133867807156601153291571344}
noncomputable def t7 : RBox := {lo := 28028460688506347428207030280, hi := 28028460688514741315477216800}
noncomputable def t8 : RBox := {lo := 75749719640578093401463545820, hi := 75749719640581604485770638839}
noncomputable def t9 : RBox := {lo := -6096923757675943196402281735, hi := -6096923757674497316018478115}
noncomputable def t10 : RBox := {lo := -15283380517576423622822511970, hi := -15283380517575825854901779971}
noncomputable def t11 : RBox := {lo := 573662797108871276386922924, hi := 573662797109120302460532369}
noncomputable def t12 : RBox := {lo := 2296800950435491535402168534, hi := 2296800950435595049028908807}
noncomputable def t13 : RBox := {lo := 35462470994773703375313929, hi := 35462470994815999371491650}
noncomputable def t14 : RBox := {lo := -59635827272770073255206325027, hi := 59635827272770073255206325027}
noncomputable def t15 : RBox := {lo := -23181157215230757642013722002, hi := 23181157215230757642013722002}
noncomputable def t16 : RBox := {lo := -8640213556041747340148343249, hi := 8640213556041747340148343249}
noncomputable def t17 : RBox := {lo := -3093218066606913743155163705, hi := 3093218066606913743155163705}
noncomputable def t18 : RBox := {lo := -1065600167768991214941304342, hi := 1065600167768991214941304342}
noncomputable def t19 : RBox := {lo := -353926841911464894018194304, hi := 353926841911464894018194304}
noncomputable def t20 : RBox := {lo := -113558584130671164338288672, hi := 113558584130671164338288672}
noncomputable def t21 : RBox := {lo := -35266513336522412873203574, hi := 35266513336522412873203574}
noncomputable def t22 : RBox := {lo := -10621228359676316661276951, hi := 10621228359676316661276951}
noncomputable def t23 : RBox := {lo := -3107889364519333518196917, hi := 3107889364519333518196917}
noncomputable def t24 : RBox := {lo := -885138717642571691851745, hi := 885138717642571691851745}
noncomputable def t25 : RBox := {lo := -245781283221030089397521, hi := 245781283221030089397521}
noncomputable def t26 : RBox := {lo := -66645088121390481702150, hi := 66645088121390481702150}
noncomputable def t27 : RBox := {lo := -17672863099913800238592, hi := 17672863099913800238592}
noncomputable def t28 : RBox := {lo := -4589288261443940474514, hi := 4589288261443940474514}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 534397849612598033175569983629, hi := 534397849612740502416964706407}
noncomputable def t1 : RBox := {lo := 37810011682425707760461036743, hi := 37810011682591550424492721890}
noncomputable def t2 : RBox := {lo := -889743510270384551376508391805, hi := -889743510270237203031227751436}
noncomputable def t3 : RBox := {lo := 27988475507964415035413389191, hi := 27988475508070466005695896592}
noncomputable def t4 : RBox := {lo := 645376572783780876861954527840, hi := 645376572783845434198859224240}
noncomputable def t5 : RBox := {lo := -54758069036458695855634222194, hi := -54758069036424248219801982937}
noncomputable def t6 : RBox := {lo := -271686031507132361227704767472, hi := -271686031507115699281577353415}
noncomputable def t7 : RBox := {lo := 25291111961062144126044632701, hi := 25291111961069700837043101586}
noncomputable def t8 : RBox := {lo := 76423717600298001464621363170, hi := 76423717600301321045499471030}
noncomputable def t9 : RBox := {lo := -5367744937346352151568382500, hi := -5367744937344903841562373583}
noncomputable def t10 : RBox := {lo := -15453497585249361983834367138, hi := -15453497585248727828855915572}
noncomputable def t11 : RBox := {lo := 436840520699280777307262717, hi := 436840520699557981267517467}
noncomputable def t12 : RBox := {lo := 2325619378504694554879562761, hi := 2325619378504813865261776415}
noncomputable def t13 : RBox := {lo := 55149369759226232989947346, hi := 55149369759276092621095395}
noncomputable def t14 : RBox := {lo := -59635827272770073255206325027, hi := 59635827272770073255206325027}
noncomputable def t15 : RBox := {lo := -23181157215230757642013722002, hi := 23181157215230757642013722002}
noncomputable def t16 : RBox := {lo := -8640213556041747340148343249, hi := 8640213556041747340148343249}
noncomputable def t17 : RBox := {lo := -3093218066606913743155163705, hi := 3093218066606913743155163705}
noncomputable def t18 : RBox := {lo := -1065600167768991214941304342, hi := 1065600167768991214941304342}
noncomputable def t19 : RBox := {lo := -353926841911464894018194304, hi := 353926841911464894018194304}
noncomputable def t20 : RBox := {lo := -113558584130671164338288672, hi := 113558584130671164338288672}
noncomputable def t21 : RBox := {lo := -35266513336522412873203574, hi := 35266513336522412873203574}
noncomputable def t22 : RBox := {lo := -10621228359676316661276951, hi := 10621228359676316661276951}
noncomputable def t23 : RBox := {lo := -3107889364519333518196917, hi := 3107889364519333518196917}
noncomputable def t24 : RBox := {lo := -885138717642571691851745, hi := 885138717642571691851745}
noncomputable def t25 : RBox := {lo := -245781283221030089397521, hi := 245781283221030089397521}
noncomputable def t26 : RBox := {lo := -66645088121390481702150, hi := 66645088121390481702150}
noncomputable def t27 : RBox := {lo := -17672863099913800238592, hi := 17672863099913800238592}
noncomputable def t28 : RBox := {lo := -4589288261443940474514, hi := 4589288261443940474514}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein7

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein9
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein9
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N0_right
noncomputable def t0 : RBox := {lo := 605365557382180493631069218907, hi := 605365557382352959360858647297}
noncomputable def t1 : RBox := {lo := 169565919880559690283463010170, hi := 169565919880759686781405130432}
noncomputable def t2 : RBox := {lo := -931795867709845887899869622298, hi := -931795867709669445009309258651}
noncomputable def t3 : RBox := {lo := -145312854860992720572786584200, hi := -145312854860867351899625310514}
noncomputable def t4 : RBox := {lo := 622132053362007275702123884390, hi := 622132053362081846847430086627}
noncomputable def t5 : RBox := {lo := 35706268276574729192001551923, hi := 35706268276612925140483172263}
noncomputable def t6 : RBox := {lo := -236855394506246711047709000212, hi := -236855394506229487175726976258}
noncomputable def t7 : RBox := {lo := 3258090993264099459765015992, hi := 3258090993271067195810697014}
noncomputable def t8 : RBox := {lo := 58450554917120036656318194012, hi := 58450554917122611006537779629}
noncomputable def t9 : RBox := {lo := -4032488213219993910130210758, hi := -4032488213219108526718906656}
noncomputable def t10 : RBox := {lo := -10046495091273870911863894100, hi := -10046495091273581170000809595}
noncomputable def t11 : RBox := {lo := 1167131754046480829117473878, hi := 1167131754046573335887279891}
noncomputable def t12 : RBox := {lo := 1254286673237585191266652113, hi := 1254286673237614749437573759}
noncomputable def t13 : RBox := {lo := -201245381137807538532278116, hi := -201245381137797880812617639}
noncomputable def t14 : RBox := {lo := -24725698809176516053168060546, hi := 24725698809176516053168060546}
noncomputable def t15 : RBox := {lo := -8955548517723090074167299394, hi := 8955548517723090074167299394}
noncomputable def t16 : RBox := {lo := -3117343267724612720253941592, hi := 3117343267724612720253941592}
noncomputable def t17 : RBox := {lo := -1043611529103946578452946112, hi := 1043611529103946578452946112}
noncomputable def t18 : RBox := {lo := -336330703192688062311941054, hi := 336330703192688062311941054}
noncomputable def t19 : RBox := {lo := -104464247929191556467561863, hi := 104464247929191556467561863}
noncomputable def t20 : RBox := {lo := -31311921055406004370038208, hi := 31311921055406004370038208}
noncomputable def t21 : RBox := {lo := -9069918620381098445985624, hi := 9069918620381098445985624}
noncomputable def t22 : RBox := {lo := -2542619576258117963444198, hi := 2542619576258117963444198}
noncomputable def t23 : RBox := {lo := -690845821005163497155363, hi := 690845821005163497155363}
noncomputable def t24 : RBox := {lo := -182193425404558644194995, hi := 182193425404558644194995}
noncomputable def t25 : RBox := {lo := -46703709063382411011594, hi := 46703709063382411011594}
noncomputable def t26 : RBox := {lo := -11652904893164252489548, hi := 11652904893164252489548}
noncomputable def t27 : RBox := {lo := -2833736695269006434692, hi := 2833736695269006434692}
noncomputable def t28 : RBox := {lo := -672493511073217294268, hi := 672493511073217294268}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_right
namespace N1_right
noncomputable def t0 : RBox := {lo := 591165432265968608758287079912, hi := 591165432266110259605276998427}
noncomputable def t1 : RBox := {lo := 155001729746009109798635320134, hi := 155001729746173399385591304305}
noncomputable def t2 : RBox := {lo := -915134525199863478120788667543, hi := -915134525199718475194284673725}
noncomputable def t3 : RBox := {lo := -126183521945859327441938410424, hi := -126183521945756216977481464812}
noncomputable def t4 : RBox := {lo := 613506120086188790114456588199, hi := 613506120086250207421621517384}
noncomputable def t5 : RBox := {lo := 24494390619679776732597695897, hi := 24494390619711313196862567832}
noncomputable def t6 : RBox := {lo := -234189388031273117819028211240, hi := -234189388031258834422975863898}
noncomputable def t7 : RBox := {lo := 7169031003612025130043747904, hi := 7169031003617847917899650727}
noncomputable def t8 : RBox := {lo := 57876400345449285183859756859, hi := 57876400345451465035146314387}
noncomputable def t9 : RBox := {lo := -4943241685584564863198770381, hi := -4943241685583798748354525310}
noncomputable def t10 : RBox := {lo := -9951228001178267868760853552, hi := -9951228001178008679087383083}
noncomputable def t11 : RBox := {lo := 1318108745620848407039940569, hi := 1318108745620935064311596400}
noncomputable def t12 : RBox := {lo := 1241325247514899819877639881, hi := 1241325247514929094071635838}
noncomputable def t13 : RBox := {lo := -219801453023136476948551981, hi := -219801453023126353177856461}
noncomputable def t14 : RBox := {lo := -24725698809176516053168060546, hi := 24725698809176516053168060546}
noncomputable def t15 : RBox := {lo := -8955548517723090074167299394, hi := 8955548517723090074167299394}
noncomputable def t16 : RBox := {lo := -3117343267724612720253941592, hi := 3117343267724612720253941592}
noncomputable def t17 : RBox := {lo := -1043611529103946578452946112, hi := 1043611529103946578452946112}
noncomputable def t18 : RBox := {lo := -336330703192688062311941054, hi := 336330703192688062311941054}
noncomputable def t19 : RBox := {lo := -104464247929191556467561863, hi := 104464247929191556467561863}
noncomputable def t20 : RBox := {lo := -31311921055406004370038208, hi := 31311921055406004370038208}
noncomputable def t21 : RBox := {lo := -9069918620381098445985624, hi := 9069918620381098445985624}
noncomputable def t22 : RBox := {lo := -2542619576258117963444198, hi := 2542619576258117963444198}
noncomputable def t23 : RBox := {lo := -690845821005163497155363, hi := 690845821005163497155363}
noncomputable def t24 : RBox := {lo := -182193425404558644194995, hi := 182193425404558644194995}
noncomputable def t25 : RBox := {lo := -46703709063382411011594, hi := 46703709063382411011594}
noncomputable def t26 : RBox := {lo := -11652904893164252489548, hi := 11652904893164252489548}
noncomputable def t27 : RBox := {lo := -2833736695269006434692, hi := 2833736695269006434692}
noncomputable def t28 : RBox := {lo := -672493511073217294268, hi := 672493511073217294268}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_right
namespace N0_left
noncomputable def t0 : RBox := {lo := 605365557382180493631069218907, hi := 605365557382352959360858647297}
noncomputable def t1 : RBox := {lo := -113043946587173124520936753621, hi := -113043946587039793522308673447}
noncomputable def t2 : RBox := {lo := -414131496759931505733275387688, hi := -414131496759853086670804114956}
noncomputable def t3 : RBox := {lo := 43055660699516252414703795708, hi := 43055660699553398688233061985}
noncomputable def t4 : RBox := {lo := 122890282145581684089308421608, hi := 122890282145596414192084955383}
noncomputable def t5 : RBox := {lo := -4702060019965488084343463014, hi := -4702060019960458165201850459}
noncomputable def t6 : RBox := {lo := -20793889229629340887590364902, hi := -20793889229627828778115948533}
noncomputable def t7 : RBox := {lo := -190688453195563146348316972, hi := -190688453195155341037915888}
noncomputable def t8 : RBox := {lo := 2280649605057571922575439364, hi := 2280649605057672369710969606}
noncomputable def t9 : RBox := {lo := 104894272477172360193064076, hi := 104894272477195391047435244}
noncomputable def t10 : RBox := {lo := -174221595174591336241911422, hi := -174221595174586311674724873}
noncomputable def t11 : RBox := {lo := -13493233485677895713148680, hi := -13493233485676826240538008}
noncomputable def t12 : RBox := {lo := 9667222163102110946329333, hi := 9667222163102338761398353}
noncomputable def t13 : RBox := {lo := 1034045273310891356153655, hi := 1034045273310940979749036}
noncomputable def t14 : RBox := {lo := -84697569499101507665030968, hi := 84697569499101507665030968}
noncomputable def t15 : RBox := {lo := -20451412349996429383110091, hi := 20451412349996429383110091}
noncomputable def t16 : RBox := {lo := -4745964469479573583190281, hi := 4745964469479573583190281}
noncomputable def t17 : RBox := {lo := -1059223150761490721759307, hi := 1059223150761490721759307}
noncomputable def t18 : RBox := {lo := -227574633663074075069637, hi := 227574633663074075069637}
noncomputable def t19 : RBox := {lo := -47123089918544105667460, hi := 47123089918544105667460}
noncomputable def t20 : RBox := {lo := -9416392055435665704734, hi := 9416392055435665704734}
noncomputable def t21 : RBox := {lo := -1818389647599499070968, hi := 1818389647599499070968}
noncomputable def t22 : RBox := {lo := -339839367824252017804, hi := 339839367824252017804}
noncomputable def t23 : RBox := {lo := -61557670487205021490, hi := 61557670487205021490}
noncomputable def t24 : RBox := {lo := -10822871042022909343, hi := 10822871042022909343}
noncomputable def t25 : RBox := {lo := -1849566266381483885, hi := 1849566266381483885}
noncomputable def t26 : RBox := {lo := -307653221096403378, hi := 307653221096403378}
noncomputable def t27 : RBox := {lo := -49876445975286458, hi := 49876445975286458}
noncomputable def t28 : RBox := {lo := -7891014557979819, hi := 7891014557979819}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N0_left
namespace N1_left
noncomputable def t0 : RBox := {lo := 591165432265968608758287079912, hi := 591165432266110259605276998427}
noncomputable def t1 : RBox := {lo := -103334486497448932923727536203, hi := -103334486497339406532423546756}
noncomputable def t2 : RBox := {lo := -406726455644383768053683852241, hi := -406726455644319322308570966100}
noncomputable def t3 : RBox := {lo := 37387710206149990215550063648, hi := 37387710206180541464278047533}
noncomputable def t4 : RBox := {lo := 121186394091099020269522289027, hi := 121186394091111152083283262693}
noncomputable def t5 : RBox := {lo := -3225598764735646182302889591, hi := -3225598764731493232276239789}
noncomputable def t6 : RBox := {lo := -20559836534981453416210981508, hi := -20559836534980199455515027832}
noncomputable def t7 : RBox := {lo := -419586633956600152487953952, hi := -419586633956259358319890138}
noncomputable def t8 : RBox := {lo := 2258246988025456029121795116, hi := 2258246988025541083523465399}
noncomputable def t9 : RBox := {lo := 128585060357613420675583852, hi := 128585060357633349080819511}
noncomputable def t10 : RBox := {lo := -172569518081704115185881455, hi := -172569518081699620440405092}
noncomputable def t11 : RBox := {lo := -15238681496337363950335876, hi := -15238681496336362103889980}
noncomputable def t12 : RBox := {lo := 9567323962247981736860372, hi := 9567323962248207363220791}
noncomputable def t13 : RBox := {lo := 1129390658709340005276848, hi := 1129390658709392023550145}
noncomputable def t14 : RBox := {lo := -84697569499101507665030968, hi := 84697569499101507665030968}
noncomputable def t15 : RBox := {lo := -20451412349996429383110091, hi := 20451412349996429383110091}
noncomputable def t16 : RBox := {lo := -4745964469479573583190281, hi := 4745964469479573583190281}
noncomputable def t17 : RBox := {lo := -1059223150761490721759307, hi := 1059223150761490721759307}
noncomputable def t18 : RBox := {lo := -227574633663074075069637, hi := 227574633663074075069637}
noncomputable def t19 : RBox := {lo := -47123089918544105667460, hi := 47123089918544105667460}
noncomputable def t20 : RBox := {lo := -9416392055435665704734, hi := 9416392055435665704734}
noncomputable def t21 : RBox := {lo := -1818389647599499070968, hi := 1818389647599499070968}
noncomputable def t22 : RBox := {lo := -339839367824252017804, hi := 339839367824252017804}
noncomputable def t23 : RBox := {lo := -61557670487205021490, hi := 61557670487205021490}
noncomputable def t24 : RBox := {lo := -10822871042022909343, hi := 10822871042022909343}
noncomputable def t25 : RBox := {lo := -1849566266381483885, hi := 1849566266381483885}
noncomputable def t26 : RBox := {lo := -307653221096403378, hi := 307653221096403378}
noncomputable def t27 : RBox := {lo := -49876445975286458, hi := 49876445975286458}
noncomputable def t28 : RBox := {lo := -7891014557979819, hi := 7891014557979819}
noncomputable def ts : Fin 29 → RBox := ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28]
end N1_left
end SharpPlanar.Bernstein9

end OAI
end


