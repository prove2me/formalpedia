-- Prove2me | Definitions.hex_1b.hex_00.Def_OAIQ098E239
-- name    : OAIQ098E239
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-06T19:54:44.022996+00:00
-- url     : https://prove2.me/theorems/1b006575-6502-47f0-87cb-c0d8c518b1b7
-- title:
--   Definitions bundle OAIQ098E239 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 797 declarations of OpenAI's Lean: 783 definitions, 9 instances and 5 theorems. The definitions and types are `OAI.SharpPlanar.CachedData.trans86_r2_8`, `OAI.SharpPlanar.CachedData.trans86_r2_9`, `OAI.SharpPlanar.CachedData.trans86_r3`, `OAI.SharpPlanar.CachedData.trans86_r3_0`, `OAI.SharpPlanar.CachedData.trans86_r3_1`, `OAI.SharpPlanar.CachedData.trans86_r3_10`, `OAI.SharpPlanar.CachedData.trans86_r3_11`, `OAI.SharpPlanar.CachedData.trans86_r3_12`, `OAI.SharpPlanar.CachedData.trans86_r3_13`, `OAI.SharpPlanar.CachedData.trans86_r3_14`, `OAI.SharpPlanar.CachedData.trans86_r3_15`, `OAI.SharpPlanar.CachedData.trans86_r3_2`, `OAI.SharpPlanar.CachedData.trans86_r3_3`, `OAI.SharpPlanar.CachedData.trans86_r3_4`, `OAI.SharpPlanar.CachedData.trans86_r3_5`, `OAI.SharpPlanar.CachedData.trans86_r3_6`, `OAI.SharpPlanar.CachedData.trans86_r3_7`, `OAI.SharpPlanar.CachedData.trans86_r3_8`, `OAI.SharpPlanar.CachedData.trans86_r3_9`, `OAI.SharpPlanar.CachedData.trans86_r4`, `OAI.SharpPlanar.CachedData.trans86_r4_0`, `OAI.SharpPlanar.CachedData.trans86_r4_1`, `OAI.SharpPlanar.CachedData.trans86_r4_10`, `OAI.SharpPlanar.CachedData.trans86_r4_11`, `OAI.SharpPlanar.CachedData.trans86_r4_12`, `OAI.SharpPlanar.CachedData.trans86_r4_13`, `OAI.SharpPlanar.CachedData.trans86_r4_14`, `OAI.SharpPlanar.CachedData.trans86_r4_15`, `OAI.SharpPlanar.CachedData.trans86_r4_2`, `OAI.SharpPlanar.CachedData.trans86_r4_3`, `OAI.SharpPlanar.CachedData.trans86_r4_4`, `OAI.SharpPlanar.CachedData.trans86_r4_5`, `OAI.SharpPlanar.CachedData.trans86_r4_6`, `OAI.SharpPlanar.CachedData.trans86_r4_7`, `OAI.SharpPlanar.CachedData.trans86_r4_8`, `OAI.SharpPlanar.CachedData.trans86_r4_9`, `OAI.SharpPlanar.CachedData.trans86_r5`, `OAI.SharpPlanar.CachedData.trans86_r5_0`, `OAI.SharpPlanar.CachedData.trans86_r5_1`, `OAI.SharpPlanar.CachedData.trans86_r5_10` and 743 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: `PlanarPacking_AtomTail`, `PlanarPacking_BarrierProduct`, `PlanarPacking_BernsteinBoxes`, `PlanarPacking_Cardinal`, `PlanarPacking_Certificate_Residual12`, `PlanarPacking_Certificate_Residual13`, `PlanarPacking_Certificate_Residual15`, `PlanarPacking_Certificate_Residual16`, `PlanarPacking_Certificate_Residual19`, `PlanarPacking_Certificate_Residual21`, `PlanarPacking_Certificate_Residual24`, `PlanarPacking_Certificate_Residual25`, `PlanarPacking_Certificate_Residual27`, `PlanarPacking_Certificate_Residual28`, `PlanarPacking_Certificate_Residual31`, `PlanarPacking_Certificate_Residual33`, `PlanarPacking_Certificate_Residual36`, `PlanarPacking_Certificate_Residual37`, `PlanarPacking_Certificate_Residual39`, `PlanarPacking_Certificate_Residual40`, `PlanarPacking_Certificate_Residual43`, `PlanarPacking_Certificate_Residual45`, `PlanarPacking_Certificate_Residual48`, `PlanarPacking_Certificate_Residual49`, `PlanarPacking_Certificate_Residual51`, `PlanarPacking_Certificate_Residual52`, `PlanarPacking_Certificate_Residual55`, `PlanarPacking_Certificate_Residual57`, `PlanarPacking_Certificate_Residual60`, `PlanarPacking_Certificate_Residual61`, `PlanarPacking_Certificate_Residual63`, `PlanarPacking_Certificate_Residual64`, `PlanarPacking_Certificate_Residual67`, `PlanarPacking_Certificate_Residual69`, `PlanarPacking_Certificate_Residual7`, `PlanarPacking_Certificate_Residual72`, `PlanarPacking_Certificate_Residual73`, `PlanarPacking_Certificate_Residual75`, `PlanarPacking_Certificate_Residual76`, `PlanarPacking_Certificate_Residual79`, `PlanarPacking_Certificate_Residual81`, `PlanarPacking_Certificate_Residual84`, `PlanarPacking_Certificate_Residual85`, `PlanarPacking_Certificate_Residual87`, `PlanarPacking_Certificate_Residual88`, `PlanarPacking_Certificate_Residual9`, `PlanarPacking_Certificate_Residual91`, `PlanarPacking_Certificate_Residual93`, `PlanarPacking_Certificate_Residual96`, `PlanarPacking_Certificate_Residual97`, `PlanarPacking_Certificate_Residual99`, `PlanarPacking_Certificate_TableData`, `PlanarPacking_Certificate_TableList`, `PlanarPacking_Certificate_TailCoefficients`, `PlanarPacking_Certificate_TransformedPowers100`, `PlanarPacking_Certificate_TransformedPowers90`, `PlanarPacking_ContactData`, `PlanarPacking_Entire`, `PlanarPacking_Envelopes`, `PlanarPacking_FourierPairSupport`, `PlanarPacking_FullMomentBridge`, `PlanarPacking_HexLattice`, `PlanarPacking_HighMomentsBase`, `PlanarPacking_Intervals`, `PlanarPacking_RationalBounds`, `PlanarPacking_TableDensityBase`, `PlanarPacking_TableMomentsBase`, `PlanarPacking_TailHead`, `PlanarPacking_Theta`.
--
--   **Imports.** It imports the published bundle `Def_PlanarPacking`; the bundles `OAIQ098E012`, `OAIQ098E013`, `OAIQ098E015`, `OAIQ098E016` and `OAIQ098E126` of this split; the published statements `OAI.SharpPlanar.expCut_decay_e`, `OAI.SharpPlanar.expCut_smooth_e`, `OAI.SharpPlanar.hexNat_pos_e`, `OAI.SharpPlanar.hexNat_residue_e`, `OAI.SharpPlanar.tableCoords_mem_e`, `OAI.SharpPlanar.tailScalar_summable_e` and `OAI.SharpPlanar.transformedJets_summable_e`.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ098E240`; the statements `OAI.SharpPlanar.Bernstein0.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t14_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t15_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t16_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t17_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t19_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t20_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t21_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t22_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t23_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t24_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t25_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t26_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t27_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t28_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein0.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein12.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.bound28_e`, `OAI.SharpPlanar.Bernstein12.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.bound28_e`, `OAI.SharpPlanar.Bernstein12.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein12.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein13.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein13.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein15.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein15.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein16.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein16.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein19.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein19.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.bound22_e`, `OAI.SharpPlanar.Bernstein1.N0_right.bound23_e`, `OAI.SharpPlanar.Bernstein1.N0_right.bound24_e`, `OAI.SharpPlanar.Bernstein1.N0_right.bound25_e`, `OAI.SharpPlanar.Bernstein1.N0_right.bound26_e`, `OAI.SharpPlanar.Bernstein1.N0_right.bound27_e`, `OAI.SharpPlanar.Bernstein1.N0_right.bound28_e`, `OAI.SharpPlanar.Bernstein1.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t14_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t15_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t17_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t18_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t19_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t20_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t21_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t22_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t23_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t24_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t25_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t27_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t28_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein1.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t14_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t16_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t17_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t18_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t19_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t20_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t21_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t22_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t23_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t24_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t27_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t28_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t14_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t16_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t17_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t18_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t19_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t20_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t21_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t22_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t23_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t24_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t27_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t28_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein1.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein21.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein21.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein24.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein24.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein25.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein25.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein27.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein27.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.bound26_e`, `OAI.SharpPlanar.Bernstein28.N0_left.bound27_e`, `OAI.SharpPlanar.Bernstein28.N0_left.bound28_e`, `OAI.SharpPlanar.Bernstein28.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.bound26_e`, `OAI.SharpPlanar.Bernstein28.N0_right.bound27_e`, `OAI.SharpPlanar.Bernstein28.N0_right.bound28_e`, `OAI.SharpPlanar.Bernstein28.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein28.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.bound25_e`, `OAI.SharpPlanar.Bernstein28.N1_left.bound26_e`, `OAI.SharpPlanar.Bernstein28.N1_left.bound27_e`, `OAI.SharpPlanar.Bernstein28.N1_left.bound28_e`, `OAI.SharpPlanar.Bernstein28.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.bound25_e`, `OAI.SharpPlanar.Bernstein28.N1_right.bound26_e`, `OAI.SharpPlanar.Bernstein28.N1_right.bound27_e`, `OAI.SharpPlanar.Bernstein28.N1_right.bound28_e`, `OAI.SharpPlanar.Bernstein28.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein28.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein31.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein31.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.bound27_e`, `OAI.SharpPlanar.Bernstein33.N0_left.bound28_e`, `OAI.SharpPlanar.Bernstein33.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.bound27_e`, `OAI.SharpPlanar.Bernstein33.N0_right.bound28_e`, `OAI.SharpPlanar.Bernstein33.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein33.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.bound27_e`, `OAI.SharpPlanar.Bernstein33.N1_left.bound28_e`, `OAI.SharpPlanar.Bernstein33.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.bound27_e`, `OAI.SharpPlanar.Bernstein33.N1_right.bound28_e`, `OAI.SharpPlanar.Bernstein33.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein33.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein36.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein36.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein37.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_left.ts_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein37.N1_right.ts_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein39.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein39.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein3.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein3.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein40.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein40.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t14_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t15_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t16_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t17_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t14_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t15_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t16_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t17_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein4.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t14_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t15_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t16_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t17_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t14_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t15_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t16_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t17_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein4.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein7.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t2_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t2_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein7.N1_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.bound_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.bound_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein9.N0_right.t9_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.bound_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t0_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t10_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t11_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t12_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t13_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t1_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t3_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t4_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t5_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t6_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t7_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t8_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_left.t9_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.bound_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t0_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t10_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t11_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t12_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t13_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t1_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t3_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t4_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t5_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t6_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t7_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t8_contains_e`, `OAI.SharpPlanar.Bernstein9.N1_right.t9_contains_e`, `OAI.SharpPlanar.CachedData.hk1_1_23_contains_e`, `OAI.SharpPlanar.CachedData.hk1_1_4_contains_e`, `OAI.SharpPlanar.CachedData.hm0_0_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_0_1_13.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_0_1_18.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_0_1_22.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_0_1_23.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_0_1_4.contains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_0.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_15.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_16.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_17.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_25.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_26.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_27.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_28.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_6.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm0_1_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_0_0_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_0_0_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_0_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_0_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_0_0_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_0_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_0_1_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_1_0_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_1_0_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_1_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_1_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_1_0_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_1_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm12_1_1_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm13_0_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm13_0_1_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm13_0_1_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm13_1_1_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm13_1_1_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm15_0_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm15_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm15_0_1_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm15_0_1_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm15_1_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm15_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm15_1_1_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm15_1_1_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_0_0_5.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_0_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_0_1_13.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_0_1_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_0_1_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_1_0_5.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_1_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_1_1_13.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_1_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_1_1_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm16_1_1_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_0_0_13.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_0_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_0_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_0_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_0_1_10.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_0_1_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_0_1_12.contains_e`, `OAI.SharpPlanar.CachedData.hm19_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_0_1_6.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_0_1_7.contains_e`, `OAI.SharpPlanar.CachedData.hm19_0_1_9.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_1_0_13.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_1_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_1_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_1_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_1_1_10.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_1_1_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_1_1_12.contains_e`, `OAI.SharpPlanar.CachedData.hm19_1_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_1_1_6.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_1_1_7.contains_e`, `OAI.SharpPlanar.CachedData.hm19_1_1_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm19_1_1_9.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_0_14.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_0_15.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_0_16.contains_e`, `OAI.SharpPlanar.CachedData.hm1_0_0_24.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_0_25.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_0_26.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_0_5.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_0_6.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_13.contains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_17.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_21.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_22.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_27.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_30.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_0_1_8.contains_e`, `OAI.SharpPlanar.CachedData.hm1_1_0_14.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_0_15.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_0_16.contains_e`, `OAI.SharpPlanar.CachedData.hm1_1_0_24.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_0_25.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_0_26.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_0_5.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_0_6.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_13.contains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_17.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_1.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_21.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_22.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_27.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm1_1_1_8.contains_e`, `OAI.SharpPlanar.CachedData.hm21_0_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm24_0_0_5.realContains_e`, `OAI.SharpPlanar.CachedData.hm24_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm24_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm24_1_0_5.realContains_e`, `OAI.SharpPlanar.CachedData.hm24_1_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm24_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm25_0_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm25_0_0_5.realContains_e`, `OAI.SharpPlanar.CachedData.hm25_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm25_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm25_0_1_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm25_1_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm25_1_0_5.realContains_e`, `OAI.SharpPlanar.CachedData.hm25_1_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm25_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm25_1_1_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_0_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_0_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_0_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_0_1_2.contains_e`, `OAI.SharpPlanar.CachedData.hm27_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_0_1_6.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_0_1_7.contains_e`, `OAI.SharpPlanar.CachedData.hm27_0_1_9.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_1_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_1_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_1_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_1_1_2.contains_e`, `OAI.SharpPlanar.CachedData.hm27_1_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_1_1_6.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_1_1_7.contains_e`, `OAI.SharpPlanar.CachedData.hm27_1_1_9.realContains_e`, `OAI.SharpPlanar.CachedData.hm28_0_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm28_0_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm28_0_0_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm28_0_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm28_1_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm28_1_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm28_1_0_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm28_1_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm31_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm31_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm33_0_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm33_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm33_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm33_0_1_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm33_1_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm33_1_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm33_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm33_1_1_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm36_0_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm36_0_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm36_1_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm36_1_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm37_0_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm39_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm39_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_0_0_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_0_0_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_0_0_13.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_0_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_0_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_0_0_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_1_0_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_1_0_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_1_0_13.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_1_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_1_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm3_1_0_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm40_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm40_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm40_1_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm40_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_0_0_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_0_0_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_0_0_16.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_0_0_17.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_0_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_0_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_0_0_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_0_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_0_1_18.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_1_0_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_1_0_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_1_0_16.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_1_0_17.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_1_0_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_1_0_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_1_0_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_1_0_8.realContains_e`, `OAI.SharpPlanar.CachedData.hm4_1_1_18.realContains_e`, `OAI.SharpPlanar.CachedData.hm7_0_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm7_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm7_1_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm7_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_0_0_13.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_0_0_14.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_0_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_0_1_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_0_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_0_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_0_1_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_1_0_13.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_1_0_14.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_1_0_4.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_1_1_11.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_1_1_12.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_1_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_1_1_3.realContains_e`, `OAI.SharpPlanar.CachedData.hm9_1_1_7.realContains_e`, `OAI.SharpPlanar.CachedData.tm0_45_1.KContains_e`, `OAI.SharpPlanar.CachedData.tm0_61_1.KContains_e`, `OAI.SharpPlanar.CachedData.tm0_69_1.KContains_e`, `OAI.SharpPlanar.CachedData.tm0_85_1.KContains_e`, `OAI.SharpPlanar.CachedData.tm0_93_1.KContains_e`, `OAI.SharpPlanar.CachedData.tm1_45_1.KContains_e`, `OAI.SharpPlanar.CachedData.tm1_61_1.KContains_e`, `OAI.SharpPlanar.CachedData.tm1_69_1.KContains_e`, `OAI.SharpPlanar.CachedData.tm1_85_1.KContains_e`, `OAI.SharpPlanar.CachedData.tm1_93_1.KContains_e`, `OAI.SharpPlanar.Pmoment_norm_bound_e`, `OAI.SharpPlanar.atomBase_contains_e`, `OAI.SharpPlanar.atomBase_pos_e`, `OAI.SharpPlanar.atomicEnvelope_nonneg_e`, `OAI.SharpPlanar.basis_piece_integrable_e`, `OAI.SharpPlanar.bernsteinBox_contains_e`, `OAI.SharpPlanar.complexDirectFactor_disk_bound_e`, `OAI.SharpPlanar.continuous_directKernel_e`, `OAI.SharpPlanar.decay_atomBase_e`, `OAI.SharpPlanar.directDensity_series_e`, `OAI.SharpPlanar.directDensity_split_e`, `OAI.SharpPlanar.directDensity_tsum_e`, `OAI.SharpPlanar.directIntegrand_analytic_e`, `OAI.SharpPlanar.directIntegrand_disk_bound_e`, `OAI.SharpPlanar.directMoment_piece_average_error_e`, `OAI.SharpPlanar.directMoment_piece_error_e`, `OAI.SharpPlanar.directMoment_rule_error_e`, `OAI.SharpPlanar.direct_basis_integral_bound_e`, `OAI.SharpPlanar.direct_basis_integral_summable_e`, `OAI.SharpPlanar.direct_basis_pair_e`, `OAI.SharpPlanar.direct_piece_integrable_e`, `OAI.SharpPlanar.direct_positive_series_e`, `OAI.SharpPlanar.direct_spectral_bound_e`, `OAI.SharpPlanar.fullMoment_direct_e`, `OAI.SharpPlanar.normalizedH_table_e`, `OAI.SharpPlanar.pieceL_le_intCap_e`, `OAI.SharpPlanar.tableData_density_e`, `OAI.SharpPlanar.tableList_apply_e`, `OAI.SharpPlanar.tableList_discard_e`, `OAI.SharpPlanar.tableMomentK_eq_e`, `OAI.SharpPlanar.table_coeff_mass_e` and `OAI.SharpPlanar.transformEnvelope_nonneg_e`; the proofs of `OAI.SharpPlanar.CachedData.hk1_1_4_contains_e`, `OAI.SharpPlanar.CachedData.hm19_1_1_7.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_0_1_2.realContains_e`, `OAI.SharpPlanar.CachedData.hm27_1_1_2.realContains_e`, `OAI.SharpPlanar.Pmoment_norm_bound_e`, `OAI.SharpPlanar.atomBase_contains_e`, `OAI.SharpPlanar.atomBase_pos_e`, `OAI.SharpPlanar.atomicEnvelope_nonneg_e`, `OAI.SharpPlanar.basis_piece_integrable_e`, `OAI.SharpPlanar.bernsteinBox_contains_e`, `OAI.SharpPlanar.complexDirectFactor_disk_bound_e`, `OAI.SharpPlanar.continuous_directKernel_e`, `OAI.SharpPlanar.decay_atomBase_e`, `OAI.SharpPlanar.directDensity_series_e`, `OAI.SharpPlanar.directDensity_split_e`, `OAI.SharpPlanar.directDensity_tsum_e`, `OAI.SharpPlanar.directIntegrand_analytic_e`, `OAI.SharpPlanar.directIntegrand_disk_bound_e`, `OAI.SharpPlanar.directMoment_piece_average_error_e`, `OAI.SharpPlanar.directMoment_piece_error_e`, `OAI.SharpPlanar.directMoment_rule_error_e`, `OAI.SharpPlanar.direct_basis_integral_bound_e`, `OAI.SharpPlanar.direct_basis_integral_summable_e`, `OAI.SharpPlanar.direct_basis_pair_e`, `OAI.SharpPlanar.direct_piece_integrable_e`, `OAI.SharpPlanar.direct_positive_series_e`, `OAI.SharpPlanar.direct_spectral_bound_e`, `OAI.SharpPlanar.fullMoment_direct_e`, `OAI.SharpPlanar.normalizedH_table_e`, `OAI.SharpPlanar.pieceL_le_intCap_e`, `OAI.SharpPlanar.tableData_density_e`, `OAI.SharpPlanar.tableList_apply_e`, `OAI.SharpPlanar.tableList_discard_e`, `OAI.SharpPlanar.tableMomentK_eq_e` and `OAI.SharpPlanar.transformEnvelope_nonneg_e`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_64.hex_50.Def_PlanarPacking
import Definitions.hex_69.hex_b4.Def_OAIQ098E012
import Definitions.hex_a4.hex_bb.Def_OAIQ098E013
import Definitions.hex_50.hex_ed.Def_OAIQ098E015
import Definitions.hex_fb.hex_9f.Def_OAIQ098E016
import Definitions.hex_c1.hex_d5.Def_OAIQ098E126
import Theorems.hex_e6.hex_46.Thm_OAI_SharpPlanar_expCut_decay_e
import Theorems.hex_f8.hex_1c.Thm_OAI_SharpPlanar_expCut_smooth_e
import Theorems.hex_aa.hex_0d.Thm_OAI_SharpPlanar_hexNat_pos_e
import Theorems.hex_d6.hex_fe.Thm_OAI_SharpPlanar_hexNat_residue_e
import Theorems.hex_e2.hex_66.Thm_OAI_SharpPlanar_tableCoords_mem_e
import Theorems.hex_4a.hex_4e.Thm_OAI_SharpPlanar_tailScalar_summable_e
import Theorems.hex_84.hex_96.Thm_OAI_SharpPlanar_transformedJets_summable_e

section
-- module Solutions.OAIQ098_PP.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- Mathlib d13f23b's `YoungDiagram.card_transpose`. -/
@[simp]
theorem _root_.YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    have : c ∈ μ.transpose := hc
    rw [YoungDiagram.mem_transpose] at this
    exact this
  · intro a _ b _ h
    simpa using h
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    show b.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose]
    simpa using hb
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y

/-- The underlying ⋆-subalgebra of a von Neumann algebra is norm closed, found by instance search in
d13f23b (Kadison similarity, oaiq-075). -/
instance vonNeumannToStarSubalgebraIsClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have := Set.isClosed_centralizer (Set.centralizer (P.carrier))
  rw [P.centralizer_centralizer'] at this
  exact this
/-- A closed commutative ⋆-subalgebra of a C⋆-algebra is a commutative C⋆-algebra, found by instance search
in d13f23b (Kadison similarity, oaiq-075). A def, made a local instance by the port only in modules naming
`CommCStarAlgebra` or `IsMulCommutative` (`oaiport.comm_cstar_line`): as a global instance it made `whnf` time out in
FactorGeneration modules with their own `CStarAlgebra` instances on a subalgebra (oaiq-122). -/
@[reducible]
noncomputable def starSubalgebraCommCStarAlgebra {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] [IsMulCommutative A] : CommCStarAlgebra A :=
  { StarSubalgebra.cstarAlgebra A with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
/-- d13f23b's `BorelSpace Circle`, for `circleMeasurableSpace`. -/
theorem circleBorelSpace : @BorelSpace Circle _ circleMeasurableSpace :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Cardinal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Gaussian cardinal functions for planar packing

The cardinal family and Fourier kernel follow the construction in
*A sharp Fourier certificate for planar circle packing* (OpenAI, 2026).
-/

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar

noncomputable def fixed₁ (x : X) : CardinalData := ⟨-13/1000, 1, 11/25, x⟩
noncomputable def fixed₂ (x : X) : CardinalData := ⟨17/1000, 0, -46/125, x⟩

end SharpPlanar

namespace SharpPlanar
open Complex

noncomputable def complexDirectFactor (m y : ℝ) (ell : ℕ) (t : ℂ) : ℂ :=
  Complex.exp (Complex.I*Real.pi*t*m) * (Complex.I*Real.pi*t*y)^ell / (ell.factorial:ℂ)

end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Intervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Integer interval arithmetic for a planar Fourier certificate

Real and complex interval operations with precision `10^30`, including checked
Taylor bounds for the complex exponential and rational Fourier kernels.
-/

namespace SharpPlanar
namespace IntegerIntervals

instance instDecidableMulCheck (a b c : RBox) : Decidable (a.MulCheck b c) := inferInstanceAs (Decidable (_ ∧ _))

end IntegerIntervals
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_AtomTail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open IntegerBasis
noncomputable def atomBase : Fin 7 → ℝ := ![1/10000,469/1000000,7279/1000000,59165/1000000,219974/1000000,494744/1000000,828986/1000000]
noncomputable def atomRowFactor (j : Fin 7) (n : ℕ) : ℝ := (1+|D n|+Real.pi*zCap j)/Q n
noncomputable def atomRow (j : Fin 7) (n : ℕ) : ℝ :=
  if n%12∈residues then atomRowFactor j n*atomL j n else 0
noncomputable def atomRowTable (N : ℕ) : ℝ :=
  ∑ j : Fin 7, (∑ a : Fin 12, atomRow j (N+1+a.val))/(1-Real.exp (-12*Real.pi*dampingCap j))
noncomputable def atomFactorRat (j : Fin 7) (n : ℕ) : ℝ := (1+rowDUpper n+(31416/10000:ℝ)*zCap j)/rowQLower n
noncomputable def atomRowRat (j : Fin 7) (n : ℕ) : ℝ :=
  if n%12∈residues then atomFactorRat j n*(atomMass j*lambdaCap j*atomBase j^n) else 0
noncomputable def atomTableRat (N : ℕ) : ℝ := ∑ j : Fin 7,(∑ a : Fin 12,atomRowRat j (N+1+a.val))/(1-atomBase j^12)
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BarrierProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI


namespace SharpPlanar
open Set Filter
open scoped Topology

noncomputable def dividedP (a : ℕ) (u : ℝ) : ℝ :=
  (Real.pi/6)^2 * (Real.sinc (Real.pi*u/12))^2 *
    ∏ r ∈ residues.erase a, (2*Real.sin (Real.pi*(a+u-r)/12))^2

noncomputable def leftHalf : ℕ → ℝ
  | 0 => 3/2 | 1 => 1/2 | 3 => 1 | 4 => 1/2 | 7 => 3/2 | 9 => 1 | _ => 0
noncomputable def rightHalf : ℕ → ℝ
  | 0 => 1/2 | 1 => 1 | 3 => 1/2 | 4 => 3/2 | 7 => 1 | 9 => 3/2 | _ => 0

end SharpPlanar


end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableData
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

open scoped BigOperators
namespace SharpPlanar


noncomputable def tableConstant (i : Bool) : ℚ := if i then 17/1000 else -13/1000

end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_TableDensityBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite cardinal densities

Finite rational coefficient families determine the densities used in the quadrature estimates.
-/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid
open scoped BigOperators

noncomputable def tableDensity (i : Bool) (j : ℕ) (t : ℂ) : ℂ :=
  finiteDensity (fun n => (tableC i n:ℝ)) (fun n => (tableD i n:ℝ)) j t

end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_TableMomentsBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Certified quadrature and atomic bounds for the Gaussian moments -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid Numerical
open scoped BigOperators

noncomputable def tableMomentRule (a : Bool) (m : ℝ) (ell : ℕ) : ℂ :=
  ∑ j : Fin 6, pieceRule (fun t => tableDensity a j.val t * complexTransformedFactor m 1 ell t) j.val
noncomputable def tableMomentIntegral (a : Bool) (m : ℝ) (ell : ℕ) : ℂ :=
  ∑ j : Fin 6, pieceIntegral (fun t => tableDensity a j.val t * complexTransformedFactor m 1 ell t) j.val
noncomputable def tableMomentAtom (a : Bool) (m : ℝ) (ell : ℕ) : ℂ :=
  ((tableConstant a:ℝ):ℂ) * ∑ j : Fin 7,
    (if j.val=0 then 1 else 2) * Pcoeff j.val *
      complexTransformedFactor m 1 ell ((j.val:ℝ)/6)
noncomputable def tableMomentK (a : Bool) (m : ℝ) (ell : ℕ) : ℝ :=
  (tableMomentAtom a m ell + tableMomentIntegral a m ell).re

end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_HighMomentsBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Interval enclosures for direct and transformed moments of arbitrary order -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid Numerical
noncomputable def fullFactor (tr : Bool) (m : ℝ) (ell : ℕ) (t : ℂ) : ℂ :=
  if tr then complexTransformedFactor m 1 ell t else complexDirectFactor m 1 ell t
noncomputable def fullMomentRule (a tr : Bool) (m : ℝ) (ell : ℕ) : ℂ :=
  ∑ j : Fin 6, pieceRule (fun t => tableDensity a j.val t*fullFactor tr m ell t) j.val
noncomputable def fullMomentIntegral (a tr : Bool) (m : ℝ) (ell : ℕ) : ℂ :=
  ∑ j : Fin 6, pieceIntegral (fun t => tableDensity a j.val t*fullFactor tr m ell t) j.val
noncomputable def fullMomentAtom (a tr : Bool) (m : ℝ) (ell : ℕ) : ℂ :=
  ((tableConstant a:ℝ):ℂ)*∑ j : Fin 7,
    (if j.val=0 then 1 else 2)*Pcoeff j.val*fullFactor tr m ell ((j.val:ℝ)/6)
noncomputable def fullMoment (a tr : Bool) (m : ℝ) (ell : ℕ) : ℝ :=
  (fullMomentAtom a tr m ell+fullMomentIntegral a tr m ell).re
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BernsteinBoxes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open IntegerIntervals IntegerBasis Numerical
open scoped BigOperators
noncomputable def normalizedH (a : Bool) (m : ℝ) (ell : ℕ) : ℝ :=
  fullMoment a false m ell+fullMoment (!a) true m ell
noncomputable def sourcePower (a : Bool) (m y : ℝ) (nu r : ℕ) : ℝ :=
  (if a then 1 else -1)*y^r*normalizedH a m (r+nu)
def bernsteinBox (T : Fin 29 → RBox) (k : Fin 29) : RBox :=
  sumBox (fun r : Fin (k.val+1) => (T ⟨r.val,by omega⟩).scale (k.val.choose r.val) ((28).choose r.val))
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_ContactData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Contact data for cardinal interpolation

The prescribed contacts and their Gaussian transforms give summable right hand sides for the interpolation equations.
-/

namespace SharpPlanar
noncomputable def transformedJetList (p : CardinalData) : X :=
  ⟨transformedJets p,memℓp_gen (by simpa using transformedJets_summable_e p)⟩
noncomputable def g₂ : X := transformedJetList (fixed₁ 0)

end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Entire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace

namespace OAI

/-!
# Gaussian cardinal interpolation

The folded spectral representation gives the cardinal values and derivatives.
Gaussian damping then extends the radial cardinal functions to Schwartz functions.
-/

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory



open MeasureTheory
open scoped ComplexConjugate

namespace SharpPlanar

noncomputable def foldedU (n : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ)/6..((j : ℝ)+1)/6,
    u n j t * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)).re

noncomputable def foldedV (n : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ)/6..((j : ℝ)+1)/6,
    v n j t * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)).re

end SharpPlanar

namespace SharpPlanar

noncomputable def Pmoment (ell : ℕ) (s : ℝ) : ℝ :=
  (Pcoeff 0 * (0 : ℂ)^ell + ∑ j ∈ Finset.Icc (1 : ℕ) 6,
    2*Pcoeff j*(Complex.I*Real.pi*((j : ℝ)/6 : ℝ))^ell *
      Complex.exp (Complex.I*Real.pi*((j : ℝ)/6 : ℝ)*s)).re

end SharpPlanar



open Set Filter MeasureTheory
open scoped Topology FourierTransform ContDiff

namespace SharpPlanar

noncomputable def spectralForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (-1/2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ

end SharpPlanar

namespace SharpPlanar
open MeasureTheory Set

noncomputable def basisMoment (sec : Bool) (n ell : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6,
    (if sec then v n j t else u n j t) * (Complex.I*Real.pi*(t:ℂ))^ell *
      Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)).re

end SharpPlanar

namespace SharpPlanar
open MeasureTheory Set

noncomputable def cardinalSeries (p : CardinalData) (ell : ℕ) (s : ℝ) : ℝ :=
  p.C*Pmoment ell s + p.c₀*basisMoment false 0 ell s + p.d₀*basisMoment true 0 ell s +
    ∑' n : Node, (p.x (n,false)*basisMoment false n.val ell s +
      p.x (n,true)*basisMoment true n.val ell s)

end SharpPlanar

namespace SharpPlanar
open MeasureTheory Set

noncomputable def directKernel (ell : ℕ) (s t : ℝ) : ℂ :=
  (Complex.I*Real.pi*(t:ℂ))^ell * Complex.exp (Complex.I*Real.pi*(t:ℂ)*s)

end SharpPlanar


open Set Filter MeasureTheory Asymptotics
open scoped Topology ContDiff SchwartzMap

namespace SharpPlanar

noncomputable def expCutSchwartz (c : ℝ) (hc : 0 < c) : SchwartzMap ℝ ℝ where
  toFun := expCut c
  smooth' := expCut_smooth_e c
  decay' := expCut_decay_e c hc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


noncomputable def gaussianSchwartz (c : ℝ) (hc : 0 < c) : SchwartzMap E ℝ :=
  SchwartzMap.compCLM ℝ (g := fun x : E => ‖x‖^2) (Function.hasTemperateGrowth_norm_sq E)
    ⟨1, 1, fun x => by
      simp only [pow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]
      nlinarith [sq_nonneg (‖x‖-1)]⟩ (expCutSchwartz c hc)

end SharpPlanar


open scoped SchwartzMap

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableList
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

namespace SharpPlanar
open Numerical
noncomputable def tableList (a : Bool) : X := ⟨tableCoords a,tableCoords_mem_e a⟩
noncomputable def tableData (a : Bool) : CardinalData :=
  ⟨(tableConstant a:ℝ),(tableC a 0:ℝ),(tableD a 0:ℝ),tableList a⟩
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual12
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

namespace SharpPlanar.Residual12
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨12,by norm_num [residues]⟩
end SharpPlanar.Residual12

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual13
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

namespace SharpPlanar.Residual13
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨13,by norm_num [residues]⟩
end SharpPlanar.Residual13

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual15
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

namespace SharpPlanar.Residual15
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨15,by norm_num [residues]⟩
end SharpPlanar.Residual15

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual16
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

namespace SharpPlanar.Residual16
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨16,by norm_num [residues]⟩
end SharpPlanar.Residual16

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual19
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

namespace SharpPlanar.Residual19
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨19,by norm_num [residues]⟩
end SharpPlanar.Residual19

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual21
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

namespace SharpPlanar.Residual21
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨21,by norm_num [residues]⟩
end SharpPlanar.Residual21

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual24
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

namespace SharpPlanar.Residual24
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨24,by norm_num [residues]⟩
end SharpPlanar.Residual24

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual25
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

namespace SharpPlanar.Residual25
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨25,by norm_num [residues]⟩
end SharpPlanar.Residual25

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual27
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

namespace SharpPlanar.Residual27
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨27,by norm_num [residues]⟩
end SharpPlanar.Residual27

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual28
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

namespace SharpPlanar.Residual28
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨28,by norm_num [residues]⟩
end SharpPlanar.Residual28

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual31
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

namespace SharpPlanar.Residual31
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨31,by norm_num [residues]⟩
end SharpPlanar.Residual31

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual33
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

namespace SharpPlanar.Residual33
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨33,by norm_num [residues]⟩
end SharpPlanar.Residual33

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual36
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

namespace SharpPlanar.Residual36
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨36,by norm_num [residues]⟩
end SharpPlanar.Residual36

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual37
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

namespace SharpPlanar.Residual37
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨37,by norm_num [residues]⟩
end SharpPlanar.Residual37

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual39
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

namespace SharpPlanar.Residual39
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨39,by norm_num [residues]⟩
end SharpPlanar.Residual39

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual40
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

namespace SharpPlanar.Residual40
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨40,by norm_num [residues]⟩
end SharpPlanar.Residual40

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual43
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

namespace SharpPlanar.Residual43
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨43,by norm_num [residues]⟩
end SharpPlanar.Residual43

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual45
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

namespace SharpPlanar.Residual45
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨45,by norm_num [residues]⟩
end SharpPlanar.Residual45

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual48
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

namespace SharpPlanar.Residual48
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨48,by norm_num [residues]⟩
end SharpPlanar.Residual48

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual49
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

namespace SharpPlanar.Residual49
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨49,by norm_num [residues]⟩
end SharpPlanar.Residual49

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual51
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

namespace SharpPlanar.Residual51
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨51,by norm_num [residues]⟩
end SharpPlanar.Residual51

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual52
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

namespace SharpPlanar.Residual52
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨52,by norm_num [residues]⟩
end SharpPlanar.Residual52

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual55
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

namespace SharpPlanar.Residual55
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨55,by norm_num [residues]⟩
end SharpPlanar.Residual55

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual57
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

namespace SharpPlanar.Residual57
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨57,by norm_num [residues]⟩
end SharpPlanar.Residual57

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual60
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

namespace SharpPlanar.Residual60
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨60,by norm_num [residues]⟩
end SharpPlanar.Residual60

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual61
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

namespace SharpPlanar.Residual61
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨61,by norm_num [residues]⟩
end SharpPlanar.Residual61

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual63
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

namespace SharpPlanar.Residual63
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨63,by norm_num [residues]⟩
end SharpPlanar.Residual63

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual64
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

namespace SharpPlanar.Residual64
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨64,by norm_num [residues]⟩
end SharpPlanar.Residual64

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual67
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

namespace SharpPlanar.Residual67
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨67,by norm_num [residues]⟩
end SharpPlanar.Residual67

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual69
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

namespace SharpPlanar.Residual69
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨69,by norm_num [residues]⟩
end SharpPlanar.Residual69

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual7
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

namespace SharpPlanar.Residual7
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨7,by norm_num [residues]⟩
end SharpPlanar.Residual7

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual72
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

namespace SharpPlanar.Residual72
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨72,by norm_num [residues]⟩
end SharpPlanar.Residual72

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual73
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

namespace SharpPlanar.Residual73
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨73,by norm_num [residues]⟩
end SharpPlanar.Residual73

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual75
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

namespace SharpPlanar.Residual75
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨75,by norm_num [residues]⟩
end SharpPlanar.Residual75

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual76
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

namespace SharpPlanar.Residual76
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨76,by norm_num [residues]⟩
end SharpPlanar.Residual76

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual79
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

namespace SharpPlanar.Residual79
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨79,by norm_num [residues]⟩
end SharpPlanar.Residual79

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TransformedPowers90
attribute [-instance] _root_.OAI.SharpPlanar.IntegerIntervals.instDecidableSqNormCheck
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
noncomputable def trans86_r2_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r2_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r3 : Fin 16 → Fin 16 → CBox := ![trans86_r3_0,trans86_r3_1,trans86_r3_2,trans86_r3_3,trans86_r3_4,trans86_r3_5,trans86_r3_6,trans86_r3_7,trans86_r3_8,trans86_r3_9,trans86_r3_10,trans86_r3_11,trans86_r3_12,trans86_r3_13,trans86_r3_14,trans86_r3_15]
noncomputable def trans86_r4_0 : Fin 16 → CBox := ![⟨⟨4286,4290⟩,⟨2467,2471⟩⟩,⟨⟨4277,4280⟩,⟨2444,2447⟩⟩,⟨⟨4258,4261⟩,⟨2395,2398⟩⟩,⟨⟨4228,4232⟩,⟨2323,2327⟩⟩,⟨⟨4189,4193⟩,⟨2230,2234⟩⟩,⟨⟨4139,4143⟩,⟨2117,2120⟩⟩,⟨⟨4078,4081⟩,⟨1984,1988⟩⟩,⟨⟨4006,4009⟩,⟨1836,1839⟩⟩,⟨⟨3921,3924⟩,⟨1673,1676⟩⟩,⟨⟨3824,3828⟩,⟨1499,1502⟩⟩,⟨⟨3715,3719⟩,⟨1316,1320⟩⟩,⟨⟨3594,3597⟩,⟨1128,1131⟩⟩,⟨⟨3460,3463⟩,⟨937,940⟩⟩,⟨⟨3315,3318⟩,⟨747,750⟩⟩,⟨⟨3158,3161⟩,⟨559,563⟩⟩,⟨⟨2991,2994⟩,⟨378,382⟩⟩]
noncomputable def trans86_r4_1 : Fin 16 → CBox := ![⟨⟨2815,2818⟩,⟨206,209⟩⟩,⟨⟨2631,2634⟩,⟨45,48⟩⟩,⟨⟨2441,2444⟩,⟨(-103),(-100)⟩⟩,⟨⟨2247,2251⟩,⟨(-236),(-233)⟩⟩,⟨⟨2051,2055⟩,⟨(-353),(-349)⟩⟩,⟨⟨1855,1858⟩,⟨(-453),(-449)⟩⟩,⟨⟨1660,1663⟩,⟨(-535),(-532)⟩⟩,⟨⟨1470,1473⟩,⟨(-599),(-596)⟩⟩,⟨⟨1285,1288⟩,⟨(-645),(-642)⟩⟩,⟨⟨1108,1111⟩,⟨(-676),(-673)⟩⟩,⟨⟨940,944⟩,⟨(-690),(-687)⟩⟩,⟨⟨784,787⟩,⟨(-689),(-686)⟩⟩,⟨⟨640,643⟩,⟨(-676),(-673)⟩⟩,⟨⟨510,513⟩,⟨(-651),(-648)⟩⟩,⟨⟨392,395⟩,⟨(-618),(-614)⟩⟩,⟨⟨289,292⟩,⟨(-576),(-573)⟩⟩]
noncomputable def trans86_r4_2 : Fin 16 → CBox := ![⟨⟨200,203⟩,⟨(-529),(-526)⟩⟩,⟨⟨124,127⟩,⟨(-479),(-476)⟩⟩,⟨⟨62,65⟩,⟨(-427),(-424)⟩⟩,⟨⟨11,14⟩,⟨(-373),(-370)⟩⟩,⟨⟨(-28),(-25)⟩,⟨(-322),(-319)⟩⟩,⟨⟨(-56),(-53)⟩,⟨(-272),(-269)⟩⟩,⟨⟨(-77),(-74)⟩,⟨(-226),(-223)⟩⟩,⟨⟨(-89),(-86)⟩,⟨(-183),(-180)⟩⟩,⟨⟨(-95),(-92)⟩,⟨(-146),(-143)⟩⟩,⟨⟨(-96),(-93)⟩,⟨(-112),(-109)⟩⟩,⟨⟨(-92),(-89)⟩,⟨(-83),(-80)⟩⟩,⟨⟨(-87),(-84)⟩,⟨(-59),(-56)⟩⟩,⟨⟨(-79),(-76)⟩,⟨(-39),(-36)⟩⟩,⟨⟨(-70),(-67)⟩,⟨(-23),(-21)⟩⟩,⟨⟨(-60),(-57)⟩,⟨(-11),(-8)⟩⟩,⟨⟨(-51),(-48)⟩,⟨(-2),1⟩⟩]
noncomputable def trans86_r4_3 : Fin 16 → CBox := ![⟨⟨(-42),(-39)⟩,⟨4,7⟩⟩,⟨⟨(-33),(-31)⟩,⟨8,11⟩⟩,⟨⟨(-26),(-23)⟩,⟨10,13⟩⟩,⟨⟨(-20),(-17)⟩,⟨11,14⟩⟩,⟨⟨(-14),(-11)⟩,⟨11,14⟩⟩,⟨⟨(-10),(-7)⟩,⟨10,13⟩⟩,⟨⟨(-7),(-4)⟩,⟨9,12⟩⟩,⟨⟨(-4),(-1)⟩,⟨7,10⟩⟩,⟨⟨(-2),1⟩,⟨6,9⟩⟩,⟨⟨(-1),1⟩,⟨4,7⟩⟩,⟨⟨0,3⟩,⟨3,6⟩⟩,⟨⟨0,3⟩,⟨2,5⟩⟩,⟨⟨0,3⟩,⟨1,4⟩⟩,⟨⟨0,3⟩,⟨0,3⟩⟩,⟨⟨0,3⟩,⟨0,2⟩⟩,⟨⟨0,3⟩,⟨(-1),2⟩⟩]
noncomputable def trans86_r4_4 : Fin 16 → CBox := ![⟨⟨0,2⟩,⟨(-1),2⟩⟩,⟨⟨0,2⟩,⟨(-1),1⟩⟩,⟨⟨0,2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans86_r4 : Fin 16 → Fin 16 → CBox := ![trans86_r4_0,trans86_r4_1,trans86_r4_2,trans86_r4_3,trans86_r4_4,trans86_r4_5,trans86_r4_6,trans86_r4_7,trans86_r4_8,trans86_r4_9,trans86_r4_10,trans86_r4_11,trans86_r4_12,trans86_r4_13,trans86_r4_14,trans86_r4_15]
noncomputable def trans86_r5_0 : Fin 16 → CBox := ![⟨⟨(-86497426498862214504226),(-86497425714851105086758)⟩,⟨(-43837745087696734046777),(-43837744303685624629333)⟩⟩,⟨⟨(-86388292859227481799719),(-86388292076546401426007)⟩,⟨(-43476450287222606135366),(-43476449504541525761678)⟩⟩,⟨⟨(-86167860771570972013097),(-86167859991544782266523)⟩,⟨(-42757727983543153559063),(-42757727203516963812511)⟩⟩,⟨⟨(-85831884888523559893127),(-85831884112464117292057)⟩,⟨(-41689290235436000120156),(-41689289459376557519108)⟩⟩,⟨⟨(-85374205781456327515619),(-85374205010656136405608)⟩,⟨(-40282647562329553362039),(-40282646791529362252050)⟩⟩,⟨⟨(-84786994445478219108430),(-84786993681204178224086)⟩,⟨(-38553036503647575954482),(-38553035739373535070159)⟩⟩,⟨⟨(-84061068694911295908581),(-84061067938398722749369)⟩,⟨(-36519317682952081255828),(-36519316926439508096635)⟩⟩,⟨⟨(-83186273347715820751120),(-83186272600162584061460)⟩,⟨(-34203840279657013967136),(-34203839532103777277493)⟩⟩,⟨⟨(-82151914255560095353725),(-82151913518121269554448)⟩,⟨(-31632268372745123808935),(-31632267635306298009674)⟩⟩,⟨⟨(-80947234535313866132183),(-80947233809096328089546)⟩,⟨(-28833364538124544671950),(-28833363811907006629329)⟩⟩,⟨⟨(-79561919841747607224711),(-79561919127805292926998)⟩,⟨(-25838726390821846534996),(-25838725676879532237296)⟩⟩,⟨⟨(-77986618239814887555269),(-77986617539084143966202)⟩,⟨(-22682472484387577650982),(-22682471783656834061926)⟩⟩,⟨⟨(-76213459241662428559013),(-76213458555076318491945)⟩,⟨(-19400875112207014174675),(-19400874425620904107616)⟩⟩,⟨⟨(-74236555925115451666343),(-74236555253542264138868)⟩,⟨(-16031939078709077493064),(-16031938407135889965596)⟩⟩,⟨⟨(-72052473800059970987023),(-72052473144301512682557)⟩,⟨(-12614927378769222140136),(-12614926723010763835675)⟩⟩,⟨⟨(-69660650289406543137941),(-69660649650193973347764)⟩,⟨(-9189836879621297277378),(-9189836240408727487204)⟩⟩]
noncomputable def trans86_r5_1 : Fin 16 → CBox := ![⟨⟨(-67063749382530599823953),(-67063748760524427942430)⟩,⟨(-5796829456492510423117),(-5796828834486338541595)⟩⟩,⟨⟨(-64267937231537287059385),(-64267936627323079511442)⟩,⟨(-2475626491088392207050),(-2475625886874184659106)⟩⟩,⟨⟨(-61283066206889027694610),(-61283065620979542957733)⟩,⟨735122914233923916007,735123500143408652888⟩⟩,⟨⟨(-58122757201378035625518),(-58122756634209142200300)⟩,⟨3798487348919645002631,3798487916088538427854⟩⟩,⟨⟨(-54804372739096044420156),(-54804372191030728617367)⟩,⟨6679897438970130763942,6679897987035446566739⟩⟩,⟨⟨(-51348876652750622495036),(-51348876124074264137340)⟩,⟨9347772788738694491465,9347773317415052849170⟩⟩,⟨⟨(-47780579655915055702804),(-47780579146842343865691)⟩,⟨11774114058681969801425,11774114567754681638549⟩⟩,⟨⟨(-44126773949068509919754),(-44126773459736633495735)⟩,⟨13935042211105724199654,13935042700437600623685⟩⟩,⟨⟨(-40417263928933131589428),(-40417263459412522395523)⟩,⟨15811267150076747975935,15811267619597357169854⟩⟩,⟨⟨(-36683803970669474880772),(-36683803520959232025970)⟩,⟨17388468930098778807266,17388469379809021662084⟩⟩,⟨⟨(-32959457959615734688540),(-32959457529653338016008)⟩,⟨18657576430880775248685,18657576860843171921232⟩⟩,⟨⟨(-29277898595903068370394),(-29277898185558355148762)⟩,⟨19614930874448184437035,19614931284792897658680⟩⟩,⟨⟨(-25672667316080709176843),(-25672666925168769041471)⟩,⟨20262324738566699971911,20262325129478640107295⟩⟩,⟨⟨(-22176417817745524368412),(-22176417446006669346997)⟩,⟨20606910399238410681530,20606910770977265702957⟩⟩,⟨⟨(-18820167503478196874690),(-18820167150590735233787)⟩,⟨20660977080187762125978,20660977433075223766890⟩⟩,⟨⟨(-15632581577190237081728),(-15632581242807520031720)⟩,⟨20441599230476083101128,20441599564858800151145⟩⟩]
noncomputable def trans86_r5_2 : Fin 16 → CBox := ![⟨⟨(-12639313964537107822260),(-12639313648274201127452)⟩,⟨19970164099083121008826,19970164415346027703642⟩⟩,⟨⟨(-9862427669093118652187),(-9862427370515985347655)⟩,⟨19271790816639026404321,19271791115216159708859⟩⟩,⟨⟨(-7319914645831666170061),(-7319914364476420238531)⟩,⟨18374657512112703144318,18374657793467949075853⟩⟩,⟨⟨(-5025331850790490025390),(-5025331586154225938074)⟩,⟨17309256674765575061996,17309256939401839149315⟩⟩,⟨⟨(-2987565936906269070131),(-2987565688463357387476)⟩,⟨16107601925192679683647,16107602173635591366303⟩⟩,⟨⟨(-1210734281631431574230),(-1210734048812364193628)⟩,⟨14802411418986056649087,14802411651805124029689⟩⟩,⟨⟨305775141274269540980,305775359036455742676⟩,⟨13426294148642631598891,13426294366404817800586⟩⟩,⟨⟨1567127861069906898892,1567128064365945895565⟩,⟨12010965357830748390271,12010965561126787386942⟩⟩,⟨⟨2582739030408471069538,2582739219832828190222⟩,⟨10586516117565020565816,10586516306989377686497⟩⟩,⟨⟨3365854508058301329633,3365854684228890688440⟩,⟨9180759873114539105217,9180760049285128464021⟩⟩,⟨⟨3933034158202475052402,3933034321727873643971⟩,⟨7818675549962797274599,7818675713488195866164⟩⟩,⟨⟨4303558145245973395014,4303558296743721520238⟩,⟨6521962755053626062481,6521962906551374187702⟩⟩,⟨⟨4498779570929601274650,4498779711008940028490⟩,⟨5308719921637056079596,5308720061716394833433⟩⟩,⟨⟨4541448291559626517577,4541448420832139247044⟩,⟨4193251151843421747380,4193251281115934476845⟩⟩,⟨⟨4455031106238779875056,4455031225301154177047⟩,⟨3186002263891506307866,3186002382953880609855⟩⟩,⟨⟨4263052721333549754216,4263052830779136758252⟩,⟨2293621410128456172803,2293621519574043176837⟩⟩]
noncomputable def trans86_r5_3 : Fin 16 → CBox := ![⟨⟨3988480033875582222513,3988480134277497208320⟩,⟨1519134850700463548265,1519134951102378534070⟩⟩,⟨⟨3653169455842213973936,3653169547768166506374⟩,⟨862224274696635568547,862224366622588100984⟩⟩,⟨⟨3277393392114273354550,3277393476108115368528⟩,⟨319588649931597272085,319588733925439286064⟩⟩,⟨⟨2879457795716380037843,2879457872310991442708⟩,⟨(-114628900311858582422),(-114628823717247177556)⟩⟩,⟨⟨2475418190306068512233,2475418260008435295209⟩,⟨(-448370159020805492780),(-448370089318438709803)⟩⟩,⟨⟨2078896917902074873755,2078896981206802706892⟩,⟨(-691168195098174143626),(-691168131793446310488)⟩⟩,⟨⟨1700999882888143820031,1700999940262429704264⟩,⟨(-853651832730693352540),(-853651775356407468307)⟩⟩,⟨⟨1350326945427575613091,1350326997322827567473⟩,⟨(-947067438410093777285),(-947067386514841822903)⟩⟩,⟨⟨1033066562080294065500,1033066608919991113267⟩,⟨(-982834906781282286689),(-982834859941585238921)⟩⟩,⟨⟨753162429263936907617,753162471455974446411⟩,⟨(-972151749858866398542),(-972151707666828859748)⟩⟩,⟨⟨512537858352109441430,512537896287772527130⟩,⟨(-925655786087774077328),(-925655748152110991627)⟩⟩,⟨⟨311362447830031131225,311362481946769729739⟩,⟨(-853153298057016615470),(-853153263940278016955)⟩⟩,⟨⟨148345313941926975534,148345344558412675685⟩,⟨(-763415890024420242633),(-763415859407934542482)⟩⟩,⟨⟨21039641231802831599,21039668652275015307⟩,⟨(-664045825704697259499),(-664045798284225075790)⟩⟩,⟨⟨(-73855476691828044468),(-73855452186591737807)⟩,⟨(-561406530778787041467),(-561406506273550734806)⟩⟩,⟨⟨(-140208151868134244509),(-140208130012499117117)⟩,⟨(-460612341531550542181),(-460612319675915414789)⟩⟩]
noncomputable def trans86_r5_4 : Fin 16 → CBox := ![⟨⟨(-182191810138994860881),(-182191790689301591919)⟩,⟨(-365569562948213317001),(-365569543498520048039)⟩⟩,⟨⟨(-204055865709389411769),(-204055848435571052236)⟩,⟨(-279059519113705123857),(-279059501839886764323)⟩⟩,⟨⟨(-209933976792649764951),(-209933961484975344025)⟩,⟨(-202853543329380533470),(-202853528021706112544)⟩⟩,⟨⟨(-203692399363989065934),(-203692385826333735338)⟩,⟨(-137849733708211763750),(-137849720170556433154)⟩⟩,⟨⟨(-188818652448839280586),(-188818640503308824471)⟩,⟨(-84221726484267325365),(-84221714538736869249)⟩⟩,⟨⟨(-168348706052340440414),(-168348695532986824000)⟩,⟨(-41570622521145333860),(-41570612001791717445)⟩⟩,⟨⟨(-144829277689519802350),(-144829268446720540091)⟩,⟨(-9072433352908314993),(-9072424110109052733)⟩⟩,⟨⟨(-120310619268006413083),(-120310611163444913272)⟩,⟨14385125528106531658,14385133632668031469⟩⟩,⟨⟨(-96364404552583291156),(-96364397462154927040)⟩,⟨30081091470327195992,30081098560755560109⟩⟩,⟨⟨(-74120972021741046530),(-74120965831062147934)⟩,⟨39357978786555891219,39357984977234789816⟩⟩,⟨⟨(-54320197788334863218),(-54320192395265030363)⟩,⟨43538296451072072505,43538301844141905361⟩⟩,⟨⟨(-37370609766657388919),(-37370605077975281155)⟩,⟨43861058774946219857,43861063463628327622⟩⟩,⟨⟨(-23411936914680455206),(-23411932847838023692)⟩,⟨41437379547577775714,41437383614420207228⟩⟩,⟨⟨(-12377040672419709032),(-12377037151722550963)⟩,⟨37223380560057969179,37223384080755127248⟩⟩,⟨⟨(-4050024729706959354),(-4050021688672238905)⟩,⟨32008045707470793456,32008048748505513905⟩⟩,⟨⟨1881804928654415211,1881807549992408283⟩,⟨26413303676177929466,26413306297515922538⟩⟩]
noncomputable def trans86_r5_5 : Fin 16 → CBox := ![⟨⟨5783614502990401470,5783616757222935016⟩,⟨20903502224744984524,20903504478977518070⟩⟩,⟨⟨8037072372913621454,8037074307702613228⟩,⟨15801510646557843180,15801512581346834955⟩⟩,⟨⟨9012804637974572393,9012806295177456100⟩,⟨11308912856080381389,11308914513283265097⟩⟩,⟨⟨9050827773077983022,9050829189618422920⟩,⟨7528087498688793317,7528088915229233215⟩⟩,⟨⟨8448131064699194427,8448132272648125128⟩,⟨4484370379196587994,4484371587145518696⟩⟩,⟨⟨7452338239472330058,7452339267531249955⟩,⟨2146918926689867382,2146919954748787279⟩⟩,⟨⟨6260257641665111965,6260258514570291953⟩,⟨447315004630821624,447315877536001613⟩⟩,⟨⟨5020114906599097573,5020115646265921568⟩,⟨(-704674988312732316),(-704674248645908321)⟩⟩,⟨⟨3836329294808393819,3836329920062573770⟩,⟨(-1408433391942008010),(-1408432766687828059)⟩⟩,⟨⟨2775821446508280851,2775821974342060443⟩,⟨(-1762901217717055010),(-1762900689883275418)⟩⟩,⟨⟨1875003885367249143,1875004329973445629⟩,⟨(-1859847533165838549),(-1859847088559642062)⟩⟩,⟨⟨1146786001132468346,1146786374886947294⟩,⟨(-1779645723005808598),(-1779645349251329650)⟩⟩,⟨⟨587105722240538458,587106035677292380⟩,⟨(-1589127664402091805),(-1589127350965337884)⟩⟩,⟨⟨180667730312502153,180667992665115014⟩,⟨(-1341060435944555852),(-1341060173591942991)⟩⟩,⟨⟨(-94285998379356455),(-94285779304063135)⟩,⟨(-1074803106666620191),(-1074802887591326872)⟩⟩,⟨⟨(-262228444552049943),(-262228261939267127)⟩,⟨(-817742449748144761),(-817742267135361945)⟩⟩]
noncomputable def trans86_r5_6 : Fin 16 → CBox := ![⟨⟨(-347587267567907705),(-347587115714472886)⟩,⟨(-587165657905811384),(-587165506052376564)⟩⟩,⟨⟨(-372874069076798575),(-372873943034489393)⟩,⟨(-392296136522682970),(-392296010480373788)⟩⟩,⟨⟨(-357567734812844802),(-357567630436830393)⟩,⟨(-236287703650437898),(-236287599274423490)⟩⟩,⟨⟨(-317599937181256698),(-317599850911039362)⟩,⟨(-118037395741394371),(-118037309471177035)⟩⟩,⟨⟨(-265290908740410660),(-265290837606967824)⟩,⟨(-33733755668775183),(-33733684535332347)⟩⟩,⟨⟨(-209595445504549604),(-209595386958415950)⟩,⟨21896153246837945,21896211792971599⟩⟩,⟨⟨(-156538430842432575),(-156538382769049807)⟩,⟨54642423317678834,54642471391061603⟩⟩,⟨⟨(-109742256791096531),(-109742217389924315)⟩,⟨70147386659853356,70147426061025572⟩⟩,⟨⟨(-70972374962610185),(-70972342703688024)⟩,⟨73481626071790735,73481658330712896⟩⟩,⟨⟨(-40649648841679910),(-40649622463604295)⟩,⟨68915125268996879,68915151647072493⟩⟩,⟨⟨(-18297771926164176),(-18297750406712379)⟩,⟨59836564826745656,59836586346197453⟩⟩,⟨⟨(-2909997139486731),(-2909979614792856)⟩,⟨48776884409105190,48776901933799065⟩⟩,⟨⟨6768434703403960,6768448941116408⟩,⟨37499053990527084,37499068228239531⟩⟩,⟨⟨12037302343687512,12037313891980816⟩,⟨27123171872715926,27123183421009231⟩⟩,⟨⟨14107732069088186,14107741414795580⟩,⟨18263481966451285,18263491312158679⟩⟩,⟨⟨14025121356252703,14025128907273376⟩,⟨11160925581605966,11160933132626639⟩⟩]
noncomputable def trans86_r5_7 : Fin 16 → CBox := ![⟨⟨12635331060950056,12635337147545366⟩,⟨5800941880627766,5800947967223076⟩⟩,⟨⟨10581612798409370,10581617697537622⟩,⟨2011167249644245,2011172148772498⟩⟩,⟨⟨8321389553997108,8321393489346675⟩,⟨(-462598191178295),(-462594255828728)⟩⟩,⟨⟨6154075943873934,6154079100042642⟩,⟨(-1901215615097456),(-1901212458928748)⟩⟩,⟨⟨4253277741326874,4253280266897057⟩,⟨(-2575299449208187),(-2575296923638004)⟩⟩,⟨⟨2698719177655115,2698721195736708⟩,⟨(-2723263717700347),(-2723261699618755)⟩⟩,⟨⟨1504973623687034,1504975232776788⟩,⟨(-2540814107402622),(-2540812498312868)⟩⟩,⟨⟨645454507847869,645455788948568⟩,⟨(-2178583377938017),(-2178582096837318)⟩⟩,⟨⟨71150057006732,71151075489249⟩,⟨(-1745053911054015),(-1745052892571499)⟩⟩,⟨⟨(-275714105997981),(-275713297113850)⟩,⟨(-1312468663467392),(-1312467854583261)⟩⟩,⟨⟨(-452476249364605),(-452475608282322)⟩,⟨(-924006363895306),(-924005722813023)⟩⟩,⟨⟨(-510488334454328),(-510487827043062)⟩,⟨(-601026251396803),(-601025743985536)⟩⟩,⟨⟨(-492349634752966),(-492349234000746)⟩,⟨(-349636466735371),(-349636065983151)⟩⟩,⟨⟨(-431114497949835),(-431114181779056)⟩,⟨(-166193781614481),(-166193465443702)⟩⟩,⟨⟨(-350779555457738),(-350779306510384)⟩,⟨(-41600866526967),(-41600617579612)⟩⟩,⟨⟨(-267496589383176),(-267496393601280)⟩,⟨35559507507962,35559703289858⟩⟩]
noncomputable def trans86_r5_8 : Fin 16 → CBox := ![⟨⟨(-191100023461247),(-191099869800931)⟩,⟨76911351961993,76911505622309⟩⟩,⟨⟨(-126667391527938),(-126667270978266)⟩,⟨93003017318229,93003137867901⟩⟩,⟨⟨(-75939006144332),(-75938911749316)⟩,⟨92654960685584,92655055080600⟩⟩,⟨⟨(-38506593519233),(-38506519681322)⟩,⟨82751808967836,82751882805746⟩⟩,⟨⟨(-12740647905853),(-12740590259907)⟩,⟨68320900125489,68320957771436⟩⟩,⟨⟨3534356066072,3534401033146⟩,⟨52772901348739,52772946315813⟩⟩,⟨⟨12585013207151,12585048230805⟩,⟨38213251281029,38213286304682⟩⟩,⟨⟨16492135819264,16492163077284⟩,⟨25762660323543,25762687581564⟩⟩,⟨⟨17008151414265,17008172588697⟩,⟨15849063905230,15849085079662⟩⟩,⟨⟨15508556362395,15508572800919⟩,⟨8451812551036,8451828989560⟩⟩,⟨⟨13003692262129,13003705005569⟩,⟨3291854332252,3291867075692⟩⟩,⟨⟨10184549788527,10184559660724⟩,⟨(-29987248378),(-29977376181)⟩⟩,⟨⟨7483522996337,7483530631252⟩,⟨(-1939835794581),(-1939828159667)⟩⟩,⟨⟨5137342812060,5137348714620⟩,⟨(-2833849236639),(-2833843334079)⟩⟩,⟨⟨3244501422691,3244505979161⟩,⟨(-3048500214866),(-3048495658397)⟩⟩,⟨⟨1813287998224,1813291514039⟩,⟨(-2849825544288),(-2849822028473)⟩⟩]
noncomputable def trans86_r5_9 : Fin 16 → CBox := ![⟨⟨799201374067,799204082527⟩,⟨(-2434810512495),(-2434807804035)⟩⟩,⟨⟨132179344794,132181430950⟩,⟨(-1939628947362),(-1939626861206)⟩⟩,⟨⟨(-264991965704),(-264990360986)⟩,⟨(-1450940294994),(-1450938690277)⟩⟩,⟨⟨(-465339874655),(-465338640621)⟩,⟨(-1017718812394),(-1017717578359)⟩⟩,⟨⟨(-531658697362),(-531657749725)⟩,⟨(-662103149608),(-662102201971)⟩⟩,⟨⟨(-514153979375),(-514153251676)⟩,⟨(-388504951340),(-388504223641)⟩⟩,⟨⟨(-450455158625),(-450454600470)⟩,⟨(-190730451137),(-190729892982)⟩⟩,⟨⟨(-366980335379),(-366979907296)⟩,⟨(-57191935552),(-57191507469)⟩⟩,⟨⟨(-280924197305),(-280923869409)⟩,⟨25537651596,25537979492⟩⟩,⟨⟨(-202384950244),(-202384699019)⟩,⟨70500838752,70501089977⟩⟩,⟨⟨(-136339247712),(-136339055418)⟩,⟨89130870814,89131063108⟩⟩,⟨⟨(-84316278412),(-84316131203)⟩,⟨90727968628,90728115837⟩⟩,⟨⟨(-45719425445),(-45719312869)⟩,⟨82390526439,82390639015⟩⟩,⟨⟨(-18804813893),(-18804727763)⟩,⟨69211880830,69211966961⟩⟩,⟨⟨(-1359535668),(-1359469821)⟩,⟨54606344424,54606410271⟩⟩,⟨⟨8863439675,8863490288⟩,⟨40673259435,40673310048⟩⟩]
noncomputable def trans86_r5_10 : Fin 16 → CBox := ![⟨⟨13894917666,13894956554⟩,⟨28543353801,28543392690⟩⟩,⟨⟨15430427839,15430457743⟩,⟨18677860999,18677890903⟩⟩,⟨⟨14798157436,14798180418⟩,⟨11108873536,11108896517⟩⟩,⟨⟨12979460279,12979477952⟩,⟨5620798063,5620815736⟩⟩,⟨⟨10656874632,10656888212⟩,⟨1879207562,1879221143⟩⟩,⟨⟨8272572600,8272583048⟩,⟨(-483693533),(-483683086)⟩⟩,⟨⟨6086512003,6086520036⟩,⟨(-1817140965),(-1817132932)⟩⟩,⟨⟨4228288968,4228295151⟩,⟨(-2424285731),(-2424279547)⟩⟩,⟨⟨2739990772,2739995529⟩,⟨(-2551331807),(-2551327049)⟩⟩,⟨⟨1609489016,1609492681⟩,⟨(-2387213648),(-2387209982)⟩⟩,⟨⟨794872170,794874994⟩,⟨(-2069256208),(-2069253385)⟩⟩,⟨⟨241345427,241347605⟩,⟨(-1691626181),(-1691624003)⟩⟩,⟨⟨(-107864437),(-107862757)⟩,⟨(-1314488520),(-1314486840)⟩⟩,⟨⟨(-305108368),(-305107070)⟩,⟨(-972622950),(-972621652)⟩⟩,⟨⟨(-395112109),(-395111105)⟩,⟨(-682857080),(-682856077)⟩⟩,⟨⟨(-413905871),(-413905094)⟩,⟨(-450077317),(-450076540)⟩⟩]
noncomputable def trans86_r5_11 : Fin 16 → CBox := ![⟨⟨(-389068312),(-389067711)⟩,⟨(-271829825),(-271829224)⟩⟩,⟨⟨(-340690176),(-340689709)⟩,⟨(-141662938),(-141662471)⟩⟩,⟨⟨(-282649866),(-282649503)⟩,⟨(-51424272),(-51423909)⟩⟩,⟨⟨(-223940001),(-223939718)⟩,⟨7261584,7261867⟩⟩,⟨⟨(-169892888),(-169892668)⟩,⟨42125281,42125502⟩⟩,⟨⟨(-123229360),(-123229187)⟩,⟨59815809,59815982⟩⟩,⟨⟨(-84905920),(-84905785)⟩,⟨65750827,65750962⟩⟩,⟨⟨(-54765930),(-54765823)⟩,⟨64144855,64144962⟩⟩,⟨⟨(-32017230),(-32017146)⟩,⟨58136186,58136270⟩⟩,⟨⟨(-15565736),(-15565670)⟩,⟨49958183,49958249⟩⟩,⟨⟨(-4235555),(-4235502)⟩,⟨41119967,41120020⟩⟩,⟨⟨3096206,3096249⟩,⟨32575755,32575798⟩⟩,⟨⟨7425892,7425926⟩,⟨24872177,24872211⟩⟩,⟨⟨9591589,9591616⟩,⟨18269571,18269598⟩⟩,⟨⟨10268355,10268378⟩,⟨12837419,12837441⟩⟩,⟨⟨9979358,9979378⟩,⟨8526381,8526400⟩⟩]
noncomputable def trans86_r5_12 : Fin 16 → CBox := ![⟨⟨9115243,9115258⟩,⟨5220493,5220509⟩⟩,⟨⟨7956547,7956561⟩,⟨2773333,2773347⟩⟩,⟨⟨6695978,6695990⟩,⟨1031799,1031811⟩⟩,⟨⟨5458672,5458682⟩,⟨(-149345),(-149335)⟩⟩,⟨⟨4319617,4319625⟩,⟨(-899508),(-899499)⟩⟩,⟨⟨3317930,3317937⟩,⟨(-1328816),(-1328809)⟩⟩,⟨⟨2468158,2468165⟩,⟨(-1527576),(-1527569)⟩⟩,⟨⟨1768888,1768895⟩,⟨(-1567482),(-1567475)⟩⟩,⟨⟨1209110,1209116⟩,⟨(-1503758),(-1503752)⟩⟩,⟨⟨772739,772744⟩,⟨(-1377677),(-1377672)⟩⟩,⟨⟨441704,441709⟩,⟨(-1219106),(-1219100)⟩⟩,⟨⟨197957,197962⟩,⟨(-1048861),(-1048856)⟩⟩,⟨⟨24672,24677⟩,⟨(-880793),(-880788)⟩⟩,⟨⟨(-93102),(-93098)⟩,⟨(-723528),(-723523)⟩⟩,⟨⟨(-168190),(-168186)⟩,⟨(-581896),(-581892)⟩⟩,⟨⟨(-211271),(-211267)⟩,⟨(-458061),(-458057)⟩⟩]
noncomputable def trans86_r5_13 : Fin 16 → CBox := ![⟨⟨(-231018),(-231014)⟩,⟨(-352381),(-352377)⟩⟩,⟨⟨(-234316),(-234312)⟩,⟨(-264066),(-264062)⟩⟩,⟨⟨(-226509),(-226505)⟩,⟨(-191652),(-191648)⟩⟩,⟨⟨(-211656),(-211652)⟩,⟨(-133336),(-133332)⟩⟩,⟨⟨(-192766),(-192762)⟩,⟨(-87202),(-87198)⟩⟩,⟨⟨(-172008),(-172004)⟩,⟨(-51378),(-51375)⟩⟩,⟨⟨(-150899),(-150895)⟩,⟨(-24118),(-24114)⟩⟩,⟨⟨(-130456),(-130452)⟩,⟨(-3852),(-3848)⟩⟩,⟨⟨(-111315),(-111312)⟩,⟨10788,10791⟩⟩,⟨⟨(-93841),(-93838)⟩,⟨20973,20976⟩⟩,⟨⟨(-78200),(-78196)⟩,⟨27686,27689⟩⟩,⟨⟨(-64420),(-64417)⟩,⟨31737,31741⟩⟩,⟨⟨(-52443),(-52440)⟩,⟨33787,33790⟩⟩,⟨⟨(-42152),(-42148)⟩,⟨34362,34366⟩⟩,⟨⟨(-33398),(-33395)⟩,⟨33883,33886⟩⟩,⟨⟨(-26021),(-26017)⟩,⟨32675,32678⟩⟩]
noncomputable def trans86_r5_14 : Fin 16 → CBox := ![⟨⟨(-19856),(-19852)⟩,⟨30989,30993⟩⟩,⟨⟨(-14745),(-14742)⟩,⟨29015,29018⟩⟩,⟨⟨(-10542),(-10539)⟩,⟨26896,26899⟩⟩,⟨⟨(-7111),(-7108)⟩,⟨24733,24736⟩⟩,⟨⟨(-4334),(-4331)⟩,⟨22600,22603⟩⟩,⟨⟨(-2104),(-2101)⟩,⟨20546,20549⟩⟩,⟨⟨(-331),(-327)⟩,⟨18604,18607⟩⟩,⟨⟨1067,1070⟩,⟨16793,16796⟩⟩,⟨⟨2154,2158⟩,⟨15123,15126⟩⟩,⟨⟨2989,2992⟩,⟨13596,13599⟩⟩,⟨⟨3619,3623⟩,⟨12209,12213⟩⟩,⟨⟨4085,4088⟩,⟨10960,10963⟩⟩,⟨⟨4419,4422⟩,⟨9837,9840⟩⟩,⟨⟨4648,4651⟩,⟨8833,8837⟩⟩,⟨⟨4796,4799⟩,⟨7940,7943⟩⟩,⟨⟨4881,4884⟩,⟨7147,7150⟩⟩]
noncomputable def trans86_r5_15 : Fin 16 → CBox := ![⟨⟨4917,4920⟩,⟨6445,6448⟩⟩,⟨⟨4918,4921⟩,⟨5826,5829⟩⟩,⟨⟨4892,4895⟩,⟨5282,5285⟩⟩,⟨⟨4848,4852⟩,⟨4804,4808⟩⟩,⟨⟨4793,4796⟩,⟨4388,4391⟩⟩,⟨⟨4730,4733⟩,⟨4025,4028⟩⟩,⟨⟨4664,4668⟩,⟨3710,3714⟩⟩,⟨⟨4599,4602⟩,⟨3441,3444⟩⟩,⟨⟨4536,4540⟩,⟨3210,3214⟩⟩,⟨⟨4479,4482⟩,⟨3016,3019⟩⟩,⟨⟨4426,4430⟩,⟨2855,2858⟩⟩,⟨⟨4382,4385⟩,⟨2725,2728⟩⟩,⟨⟨4345,4349⟩,⟨2623,2626⟩⟩,⟨⟨4317,4320⟩,⟨2548,2551⟩⟩,⟨⟨4298,4302⟩,⟨2498,2502⟩⟩,⟨⟨4289,4292⟩,⟨2474,2477⟩⟩]
noncomputable def trans86_r5 : Fin 16 → Fin 16 → CBox := ![trans86_r5_0,trans86_r5_1,trans86_r5_2,trans86_r5_3,trans86_r5_4,trans86_r5_5,trans86_r5_6,trans86_r5_7,trans86_r5_8,trans86_r5_9,trans86_r5_10,trans86_r5_11,trans86_r5_12,trans86_r5_13,trans86_r5_14,trans86_r5_15]
noncomputable def trans89_r0_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r0 : Fin 16 → Fin 16 → CBox := ![trans89_r0_0,trans89_r0_1,trans89_r0_2,trans89_r0_3,trans89_r0_4,trans89_r0_5,trans89_r0_6,trans89_r0_7,trans89_r0_8,trans89_r0_9,trans89_r0_10,trans89_r0_11,trans89_r0_12,trans89_r0_13,trans89_r0_14,trans89_r0_15]
noncomputable def trans89_r1_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r1 : Fin 16 → Fin 16 → CBox := ![trans89_r1_0,trans89_r1_1,trans89_r1_2,trans89_r1_3,trans89_r1_4,trans89_r1_5,trans89_r1_6,trans89_r1_7,trans89_r1_8,trans89_r1_9,trans89_r1_10,trans89_r1_11,trans89_r1_12,trans89_r1_13,trans89_r1_14,trans89_r1_15]
noncomputable def trans89_r2_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r2 : Fin 16 → Fin 16 → CBox := ![trans89_r2_0,trans89_r2_1,trans89_r2_2,trans89_r2_3,trans89_r2_4,trans89_r2_5,trans89_r2_6,trans89_r2_7,trans89_r2_8,trans89_r2_9,trans89_r2_10,trans89_r2_11,trans89_r2_12,trans89_r2_13,trans89_r2_14,trans89_r2_15]
noncomputable def trans89_r3_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r3 : Fin 16 → Fin 16 → CBox := ![trans89_r3_0,trans89_r3_1,trans89_r3_2,trans89_r3_3,trans89_r3_4,trans89_r3_5,trans89_r3_6,trans89_r3_7,trans89_r3_8,trans89_r3_9,trans89_r3_10,trans89_r3_11,trans89_r3_12,trans89_r3_13,trans89_r3_14,trans89_r3_15]
noncomputable def trans89_r4_0 : Fin 16 → CBox := ![⟨⟨401,404⟩,⟨441,444⟩⟩,⟨⟨401,404⟩,⟨438,441⟩⟩,⟨⟨400,403⟩,⟨431,434⟩⟩,⟨⟨399,403⟩,⟨421,425⟩⟩,⟨⟨398,402⟩,⟨409,412⟩⟩,⟨⟨397,400⟩,⟨394,397⟩⟩,⟨⟨394,398⟩,⟨375,379⟩⟩,⟨⟨391,395⟩,⟨355,358⟩⟩,⟨⟨387,391⟩,⟨333,336⟩⟩,⟨⟨382,386⟩,⟨308,312⟩⟩,⟨⟨376,380⟩,⟨282,286⟩⟩,⟨⟨369,372⟩,⟨256,259⟩⟩,⟨⟨360,363⟩,⟨228,231⟩⟩,⟨⟨350,353⟩,⟨201,204⟩⟩,⟨⟨338,342⟩,⟨173,176⟩⟩,⟨⟨325,328⟩,⟨146,149⟩⟩]
noncomputable def trans89_r4_1 : Fin 16 → CBox := ![⟨⟨311,314⟩,⟨119,122⟩⟩,⟨⟨295,298⟩,⟨93,97⟩⟩,⟨⟨278,281⟩,⟨69,73⟩⟩,⟨⟨260,263⟩,⟨48,51⟩⟩,⟨⟨241,244⟩,⟨27,30⟩⟩,⟨⟨221,224⟩,⟨9,12⟩⟩,⟨⟨202,205⟩,⟨(-7),(-4)⟩⟩,⟨⟨182,185⟩,⟨(-21),(-18)⟩⟩,⟨⟨162,165⟩,⟨(-33),(-29)⟩⟩,⟨⟨143,146⟩,⟨(-42),(-39)⟩⟩,⟨⟨124,127⟩,⟨(-49),(-46)⟩⟩,⟨⟨106,109⟩,⟨(-54),(-51)⟩⟩,⟨⟨89,92⟩,⟨(-57),(-54)⟩⟩,⟨⟨74,77⟩,⟨(-58),(-55)⟩⟩,⟨⟨59,62⟩,⟨(-57),(-54)⟩⟩,⟨⟨46,50⟩,⟨(-56),(-53)⟩⟩]
noncomputable def trans89_r4_2 : Fin 16 → CBox := ![⟨⟨35,38⟩,⟨(-53),(-50)⟩⟩,⟨⟨25,28⟩,⟨(-50),(-47)⟩⟩,⟨⟨17,20⟩,⟨(-46),(-43)⟩⟩,⟨⟨10,13⟩,⟨(-41),(-38)⟩⟩,⟨⟨4,7⟩,⟨(-36),(-33)⟩⟩,⟨⟨(-1),2⟩,⟨(-32),(-29)⟩⟩,⟨⟨(-4),(-1)⟩,⟨(-27),(-24)⟩⟩,⟨⟨(-6),(-3)⟩,⟨(-23),(-20)⟩⟩,⟨⟨(-8),(-5)⟩,⟨(-19),(-16)⟩⟩,⟨⟨(-9),(-6)⟩,⟨(-15),(-12)⟩⟩,⟨⟨(-9),(-6)⟩,⟨(-12),(-9)⟩⟩,⟨⟨(-9),(-6)⟩,⟨(-9),(-6)⟩⟩,⟨⟨(-9),(-6)⟩,⟨(-7),(-4)⟩⟩,⟨⟨(-8),(-5)⟩,⟨(-5),(-2)⟩⟩,⟨⟨(-7),(-4)⟩,⟨(-3),0⟩⟩,⟨⟨(-6),(-4)⟩,⟨(-2),1⟩⟩]
noncomputable def trans89_r4_3 : Fin 16 → CBox := ![⟨⟨(-6),(-3)⟩,⟨(-2),1⟩⟩,⟨⟨(-5),(-2)⟩,⟨(-1),2⟩⟩,⟨⟨(-4),(-1)⟩,⟨(-1),2⟩⟩,⟨⟨(-4),(-1)⟩,⟨0,3⟩⟩,⟨⟨(-3),0⟩,⟨0,2⟩⟩,⟨⟨(-3),0⟩,⟨0,3⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨0,2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩]
noncomputable def trans89_r4_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans89_r4 : Fin 16 → Fin 16 → CBox := ![trans89_r4_0,trans89_r4_1,trans89_r4_2,trans89_r4_3,trans89_r4_4,trans89_r4_5,trans89_r4_6,trans89_r4_7,trans89_r4_8,trans89_r4_9,trans89_r4_10,trans89_r4_11,trans89_r4_12,trans89_r4_13,trans89_r4_14,trans89_r4_15]
noncomputable def trans89_r5_0 : Fin 16 → CBox := ![⟨⟨32594659592761455197854,32594660676861515209582⟩,⟨(-44557830692742508072912),(-44557829608642448061166)⟩⟩,⟨⟨32374209998448297624051,32374211080642603593991⟩,⟨(-44528804899238390541158),(-44528803817044084571201)⟩⟩,⟨⟨31935423472273850622811,31935424550664474804262⟩,⟨(-44469069917829941436282),(-44469068839439317254814)⟩⟩,⟨⟨31282519919704232734434,31282520992412584123214⟩,⟨(-44375313684098587356980),(-44375312611390235968182)⟩⟩,⟨⟨30421814639684153184742,30421815704860410378183⟩,⟨(-44242703703548153432121),(-44242702638371896238663)⟩⟩,⟨⟨29361698081816653136239,29361699137649043042427⟩,⟨(-44065046394334295703519),(-44065045338501905797315)⟩⟩,⟨⟨28112604408830090041839,28112605453553750271278⟩,⟨(-43834993927494122094685),(-43834992882770461865230)⟩⟩,⟨⟨26686965391014552701404,26686966422920204864272⟩,⟨(-43544293788190715928943),(-43544292756285063766060)⟩⟩,⟨⟨25099145699848986509660,25099146717290842202569⟩,⟨(-43184075146064602243677),(-43184074128622746550754)⟩⟩,⟨⟨23365355459130345865675,23365356460534039462942⟩,⟨(-42745165043082920584547),(-42745164041679226987266)⟩⟩,⟨⟨21503535981922643784843,21503536965792196012349⟩,⟨(-42218426409110014414046),(-42218425425240462186527)⟩⟩,⟨⟨19533214987455958353851,19533215952463173788287⟩,⟨(-41595109030341200123338),(-41595108065333984688892)⟩⟩,⟨⟨17475328258150761779171,17475329202977989459622⟩,⟨(-40867203859789917133193),(-40867202914962689452733)⟩⟩,⟨⟨15352005652222913901897,15352006575648059992317⟩,⟨(-40027790513177582915955),(-40027789589752436825527)⟩⟩,⟨⟨13186320609699283507694,13186321510598325632160⟩,⟨(-39071367476795325830900),(-39071366575896283706428)⟩⟩,⟨⟨11002003737137372313674,11002004614490179090750⟩,⟨(-37994154509176320837480),(-37994153631823514060400)⟩⟩]
noncomputable def trans89_r5_1 : Fin 16 → CBox := ![⟨⟨8823122677840129801752,8823123530730487338699⟩,⟨(-36794356979537455744136),(-36794356126647098207185)⟩⟩,⟨⟨6673732202391149612996,6673733030012604401108⟩,⟨(-35472382483004848491277),(-35472381655383393703162)⟩⟩,⟨⟨4577500211986561270013,4577501013639374654844⟩,⟨(-34031001023789402846083),(-34031000222136589461250)⟩⟩,⟨⟨2557317048637786362381,2557317823734338336667⟩,⟨(-32475441368074720573083),(-32475440592978168598797)⟩⟩,⟨⟨634897061718949916454,634897809778004088026⟩,⟨(-30813417827633896533060),(-30813417079574842361490)⟩⟩,⟨⟨(-1169617301443972874880),(-1169616580791131370985)⟩,⟨(-29055083714808003772732),(-29055082994155162268840)⟩⟩,⟨⟨(-2838037618816034603520),(-2838036925835412655037)⟩,⟨(-27212909962106198150492),(-27212909269125576202012)⟩⟩,⟨⟨(-4354485975947154669487),(-4354485310793206674451)⟩,⟨(-25301489859645240068308),(-25301489194491292073276)⟩⟩,⟨⟨(-5705713825275001474484),(-5705713188005737971612)⟩,⟨(-23337273447433035182080),(-23337272810163771679212)⟩⟩,⟨⟨(-6881371624035421372796),(-6881371014606710423800)⟩,⟨(-21338237709259795845829),(-21338237099831084896839)⟩⟩,⟨⟨(-7874218569123264214243),(-7874217987402572361334)⟩,⟨(-19323501241151276617982),(-19323500659430584765080)⟩⟩,⟨⟨(-8680263194084362430630),(-8680262639843189877787)⟩,⟨(-17312894394901841392621),(-17312893840660668839785)⟩⟩,⟨⟨(-9298827538849301669923),(-9298827011781248464486)⟩,⟨(-15326497910059666846486),(-15326497382991613641056)⟩⟩,⟨⟨(-9732529987740476161560),(-9732529487434895218782)⟩,⟨(-13384164636601840346077),(-13384164136296259403306)⟩⟩,⟨⟨(-9987184608702587063644),(-9987184134662603049782)⟩,⟨(-11505040018177470376013),(-11505039544137486362157)⟩⟩,⟨⟨(-10071617806366239363285),(-10071617358059205520917)⟩,⟨(-9707097475279709601762),(-9707097026972675759399)⟩⟩]
noncomputable def trans89_r5_2 : Fin 16 → CBox := ![⟨⟨(-9997406192702569235049),(-9997405769542673830838)⟩,⟨(-8006704646470666863145),(-8006704223310771458939)⟩⟩,⟨⟨(-9778542637905865181091),(-9778542239240297109008)⟩,⟨(-6418235591787496834554),(-6418235193121928762475)⟩⟩,⟨⟨(-9431040341344474633663),(-9431039966479840788964)⟩,⟨(-4953742547434389372477),(-4953742172569755527780)⟩⟩,⟨⟨(-8972487310192746092774),(-8972486958383458201884)⟩,⟨(-3622698690778398391610),(-3622698338969110500722)⟩⟩,⟨⟨(-8421565715110156367370),(-8421565385580758661261)⟩,⟨(-2431820709921805953622),(-2431820380392408247514)⟩⟩,⟨⟨(-7797552091522521476313),(-7797551783440239724181)⟩,⟨(-1384976885110359297816),(-1384976577028077545685)⟩⟩,⟨⟨(-7119815181252668685649),(-7119814893789523634594)⟩,⟨(-483183017686861289881),(-483182730223716238826)⟩⟩,⟨⟨(-6407328307031623889677),(-6407328039330036511344)⟩,⟨275314955128003154126,275315222829590532460⟩⟩,⟨⟨(-5678212522623912892231),(-5678212273823633620028)⟩,⟨894876276888605447726,894876525688884719929⟩⟩,⟨⟨(-4949325407469191668122),(-4949325176681821604187)⟩,⟨1382226479443061267743,1382226710230431331680⟩⟩,⟨⟨(-4235908338125510587217),(-4235908124477967175008)⟩,⟨1746155009152404124407,1746155222799947536616⟩⟩,⟨⟨(-3551302470222445439396),(-3551302272833295656609)⟩,⟨1997162450068260068115,1997162647457409850904⟩⟩,⟨⟨(-2906740634830737932267),(-2906740452833063814422)⟩,⟨2147072139963745438549,2147072321961419556395⟩⟩,⟨⟨(-2311219049264378662080),(-2311218881792175407809)⟩,⟨2208621977846157000270,2208622145318360254543⟩⟩,⟨⟨(-1771449334778516444610),(-1771449180989297268067)⟩,⟨2195052469005946779562,2195052622795165956106⟩⟩,⟨⟨(-1291887999192655076377),(-1291887858252635564882)⟩,⟨2119706546269946604339,2119706687209966115834⟩⟩]
noncomputable def trans89_r5_3 : Fin 16 → CBox := ![⟨⟨(-874837450541171291512),(-874837321647205389161)⟩,⟨1995655488143090928419,1995655617037056830769⟩⟩,⟨⟨(-520609912574360038611),(-520609794934923680447)⟩,⟨1835363408363585609181,1835363526003021967345⟩⟩,⟨⟨(-227743441470412308014),(-227743334329330395510)⟩,⟨1650400434547606945368,1650400541688688857871⟩⟩,⟨⟨6742309431086573262,6742406811149547329⟩,⟨1451211968394638297579,1451212065774701271646⟩⟩,⟨⟨187063808379218725077,187063896697777512803⟩,⟨1246948486598569492756,1246948574917128280482⟩⟩,⟨⟨318378267438179645756,318378347374189002779⟩,⟨1045357365316382049768,1045357445252391406790⟩⟩,⟨⟨406488113204723226286,406488185397646519251⟩,⟨852735353786479729727,852735425979403022692⟩⟩,⟨⟨457557175362709102123,457557240427347761591⟩,⟨673937730809818647677,673937795874457307145⟩⟩,⟨⟨477848882052826588815,477848940564225314604⟩,⟨512437975622827426087,512438034134226151876⟩⟩,⟨⟨473494785335296324736,473494837844417428269⟩,⟨370430065371723065470,370430117880844169003⟩⟩,⟨⟨450299524972276340496,450299572004825886881⟩,⟨248964334666651194642,248964381699200741026⟩⟩,⟨⟨413586015281655745760,413586057415742976030⟩,⟨148107220882113523262,148107263016200753532⟩⟩,⟨⟨368082346410364937946,368082384072524219798⟩,⟨67115159814443185000,67115197476602466851⟩⟩,⟨⟨317849752096388397145,317849785691575535186⟩,⟨4613343280114095559,4613376875301233600⟩⟩,⟨⟨266249119414739724391,266249149315461014877⟩,⟨(-41229066458714968584),(-41229036557993678098)⟩⟩,⟨⟨215941979151711941413,215942005708474290597⟩,⟨(-72534447366574240442),(-72534420809811891258)⟩⟩]
noncomputable def trans89_r5_4 : Fin 16 → CBox := ![⟨⟨168920773718585676680,168920797251818249799⟩,⟨(-91568674407485994728),(-91568650874253421609)⟩⟩,⟨⟨126562473801953055491,126562494612449668643⟩,⟨(-100613656376944220718),(-100613635566447607567)⟩⟩,⟨⟨89699300470078211899,89699318831091031310⟩,⟨(-101862979268510131440),(-101862960907497312029)⟩⟩,⟨⟨58700375097575644875,58700391263188604215⟩,⟨(-97341651385491423152),(-97341635219878463811)⟩⟩,⟨⟨33558514214786405106,33558528414624369678⟩,⟨(-88849570722566269613),(-88849556522728305040)⟩⟩,⟨⟨13977043784948149633,13977056231930781664⟩,⟨(-77927178491633722705),(-77927166044651090673)⟩⟩,⟨⟨(-547647153408339802),(-547636268032528395)⟩,⟨(-65840863519278542984),(-65840852633902731578)⟩⟩,⟨⟨(-10651137661912279353),(-10651128162383798200)⟩,⟨(-53585058838504775709),(-53585049338976294556)⟩⟩,⟨⟨(-17035922772839819163),(-17035914502081784723)⟩,⟨(-41897621656410112437),(-41897613385652077997)⟩⟩,⟨⟨(-20417647692613080740),(-20417640506747561256)⟩,⟨(-31284991362917927988),(-31284984177052408503)⟩⟩,⟨⟨(-21483120431970945325),(-21483114203055620602)⟩,⟨(-22053743522935303291),(-22053737294019978568)⟩⟩,⟨⟨(-20859843261679412707),(-20859837873645430356)⟩,⟨(-14345457788375949126),(-14345452400341966775)⟩⟩,⟨⟨(-19096203692467925077),(-19096199042953624436)⟩,⟨(-8172245886964068345),(-8172241237449767705)⟩⟩,⟨⟨(-16651029946230553514),(-16651025942017811588)⟩,⟨(-3450793132053122211),(-3450789127840380286)⟩⟩,⟨⟨(-13890942801885717542),(-13890939361432984391)⟩,⟨(-33306622838809616),(-33303182386076464)⟩⟩,⟨⟨(-11093813242501010942),(-11093810292715187960)⟩,⟨2265705266701451147,2265708216487274129⟩⟩]
noncomputable def trans89_r5_5 : Fin 16 → CBox := ![⟨⟨(-8456643027260462247),(-8456640504320487916)⟩,⟨3647407592002689601,3647410114942663932⟩⟩,⟨⟨(-6106297521910485946),(-6106295368384802131)⟩,⟨4311528972881856068,4311531126407539884⟩⟩,⟨⟨(-4111708492141787144),(-4111706657852279417)⟩,⟨4443985069688848273,4443986903978356000⟩⟩,⟨⟨(-2496400909002457245),(-2496399349936605486)⟩,⟨4208797394373655646,4208798953439507404⟩⟩,⟨⟨(-1250455950798775092),(-1250454628910086581)⟩,⟨3743700052082249859,3743701373970938370⟩⟩,⟨⟨(-341279919189454235),(-341278800672090787)⟩,⟨3158737121626440753,3158738240143804201⟩⟩,⟨⟨277212071063465420,277213015206573816⟩,⟨2537131751667849414,2537132695810957810⟩⟩,⟨⟨657180651080237551,657181446361215187⟩,⟨1937740765552101417,1937741560833079053⟩⟩,⟨⟨851228585960552668,851229254185178787⟩,⟨1398480778889031279,1398481447113657398⟩⟩,⟨⟨908434831478960504,908435392155331193⟩,⟨940208995476569792,940209556152940481⟩⟩,⟨⟨871855314965541158,871855784327229532⟩,⟨570650894650509468,570651364012197842⟩⟩,⟨⟨777239941010984202,777240333117009988⟩,⟨288076975286738641,288077367392764428⟩⟩,⟨⟨652697353117479802,652697679870819321⟩,⟨84533185950988770,84533512704328289⟩⟩,⟨⟨519045827159940254,519046098914366317⟩,⟨(-51481183627869618),(-51480911873443555)⟩⟩,⟨⟨390613342645354786,390613568107675436⟩,⟨(-132921848528875748),(-132921623066555099)⟩⟩,⟨⟨276285707104062827,276285893814853869⟩,⟨(-172673094217181402),(-172672907506390359)⟩⟩]
noncomputable def trans89_r5_6 : Fin 16 → CBox := ![⟨⟨180642780822426394,180642935059577773⟩,⟨(-182528075871914834),(-182527921634763454)⟩⟩,⟨⟨105064623285429228,105064750452729054⟩,⟨(-172595360728179530),(-172595233560879704)⟩⟩,⟨⟨48728252277588298,48728356875560526⟩,⟨(-151042096827368687),(-151041992229396459)⟩⟩,⟨⟨9449342610033379,9449428474957792⟩,⟨(-124085017943548812),(-124084932078624398)⟩⟩,⟨⟨(-15649642853966781),(-15649572541858223)⟩,⟨(-96148315542301079),(-96148245230192521)⟩⟩,⟨⟨(-29643057247949118),(-29642999780075477)⟩,⟨(-70119521385743097),(-70119463917869455)⟩⟩,⟨⟨(-35461727963847435),(-35461681107156863)⟩,⟨(-47648646027916748),(-47648599171226176)⟩⟩,⟨⟨(-35684843924303091),(-35684805792645038)⟩,⟨(-29450110713940929),(-29450072582282876)⟩⟩,⟨⟨(-32436750872522075),(-32436719876510047)⟩,⟨(-15580203561840584),(-15580172565828556)⟩⟩,⟨⟨(-27361343930883914),(-27361318768689418)⟩,⟨(-5674082475234748),(-5674057313040253)⟩⟩,⟨⟨(-21649154007581445),(-21649133629828611)⟩,⟨864656624656323,864677002409157⟩⟩,⟨⟨(-16096048831895518),(-16096032359161473)⟩,⟨4722192392683483,4722208865417528⟩⟩,⟨⟨(-11176907853472545),(-11176894569855395)⟩,⟨6576375333960998,6576388617578148⟩⟩,⟨⟨(-7122078564201612),(-7122067870555434)⟩,⟨7035649015055961,7035659708702139⟩⟩,⟨⟨(-3988467637252820),(-3988459048634315)⟩,⟨6607261009336616,6607269597955121⟩⟩,⟨⟨(-1720523818213979),(-1720516931826464)⟩,⟨5687045897709585,5687052784097100⟩⟩]
noncomputable def trans89_r5_7 : Fin 16 → CBox := ![⟨⟨(-199028895683726),(-199023387521500)⟩,⟨4563798540376637,4563804048538863⟩⟩,⟨⟨722467977042676,722472376202470⟩,⟨3432394361818380,3432398760978174⟩⟩,⟨⟨1192486273190796,1192489779299125⟩,⟨2411106589398435,2411110095506764⟩⟩,⟨⟨1345937675932103,1345940465687282⟩,⟨1559838948055031,1559841737810210⟩⟩,⟨⟨1295884979626463,1295887194262259⟩,⟨897121558199827,897123772835623⟩⟩,⟨⟨1130715357054607,1130717112519146⟩,⟨414646112382734,414647867847273⟩⟩,⟨⟨914927953632331,914929342042919⟩,⟨88824163760521,88825552171110⟩⟩,⟨⟨692055156050397,692056252476689⟩,⟨(-110651308490641),(-110650212064350)⟩⟩,⟨⟨488586491680347,488587356215953⟩,⟨(-214948531221461),(-214947666685855)⟩⟩,⟨⟨318097091115277,318097772078668⟩,⟨(-252486744531846),(-252486063568455)⟩⟩,⟨⟨185071060947000,185071596170029⟩,⟨(-247061253015536),(-247060717792507)⟩⟩,⟨⟨88140822786646,88141242874902⟩,⟨(-217211021122410),(-217210601034154)⟩⟩,⟨⟨22634295052495,22634624049605⟩,⟨(-176399381689944),(-176399052692834)⟩⟩,⟨⟨(-17562398346975),(-17562140981475)⟩,⟨(-133662312585026),(-133662055219525)⟩⟩,⟨⟨(-38749301940755),(-38749101019548)⟩,⟨(-94466415267261),(-94466214346054)⟩⟩,⟨⟨(-46652697659652),(-46652540999646)⟩,⟨(-61599413692349),(-61599257032342)⟩⟩]
noncomputable def trans89_r5_8 : Fin 16 → CBox := ![⟨⟨(-46040905081113),(-46040783184159)⟩,⟨(-35983733774951),(-35983611877997)⟩⟩,⟨⟨(-40603661876541),(-40603567073696)⟩,⟨(-17356301681141),(-17356206878296)⟩⟩,⟨⟨(-32999802148471),(-32999728560336)⟩,⟨(-4795376847385),(-4795303259250)⟩⟩,⟨⟨(-24998442280853),(-24998385222234)⟩,⟨2900174498278,2900231556897⟩⟩,⟨⟨(-17659288792855),(-17659244638451)⟩,⟨6959736549252,6959780703655⟩⟩,⟨⟨(-11515787029169),(-11515752890698)⟩,⟨8492339671599,8492373810070⟩⟩,⟨⟨(-6739545749695),(-6739519396305)⟩,⟨8414210049913,8414236403303⟩⟩,⟨⟨(-3275539158190),(-3275518831020)⟩,⟨7428566490608,7428586817778⟩⟩,⟨⟨(-945252167757),(-945236518834)⟩,⟨6037892922560,6037908571483⟩⟩,⟨⟨480266769618,480278809128⟩,⟨4573557819293,4573569858803⟩⟩,⟨⟨1232908990249,1232918239141⟩,⟨3232067706850,3232076955742⟩⟩,⟨⟨1520050109226,1520057209225⟩,⟨2111021663855,2111028763854⟩⟩,⟨⟨1511683154601,1511688595558⟩,⟨1240812035314,1240817476271⟩⟩,⟨⟨1337347021868,1337351189829⟩,⟨610287179028,610291346989⟩⟩,⟨⟨1088986323423,1088989511364⟩,⟨186045944191,186049132132⟩⟩,⟨⟨826856301776,826858738990⟩,⟨(-74094414338),(-74091977124)⟩⟩]
noncomputable def trans89_r5_9 : Fin 16 → CBox := ![⟨⟨586478981236,586480841453⟩,⟨(-212478532854),(-212476672638)⟩⟩,⟨⟨385396496268,385397915816⟩,⟨(-266727173278),(-266725753731)⟩⟩,⟨⟨229034068065,229035149879⟩,⟨(-267522780660),(-267521698846)⟩⟩,⟨⟨115386537963,115387362144⟩,⟨(-238156555599),(-238155731418)⟩⟩,⟨⟨38503104646,38503731648⟩,⟨(-195119555916),(-195118928914)⟩⟩,⟨⟨(-9104830619),(-9104353637)⟩,⟨(-149212665959),(-149212188977)⟩⟩,⟨⟨(-34937611914),(-34937249487)⟩,⟨(-106819940658),(-106819578231)⟩⟩,⟨⟨(-45651282682),(-45651007320)⟩,⟨(-71126836656),(-71126561294)⟩⟩,⟨⟨(-46675115570),(-46674906634)⟩,⟨(-43167284258),(-43167075322)⟩⟩,⟨⟨(-42137878345),(-42137719769)⟩,⟨(-22654548865),(-22654390289)⟩⟩,⟨⟨(-34974934213),(-34974813977)⟩,⟨(-8595798753),(-8595678516)⟩⟩,⟨⟨(-27123870530),(-27123779351)⟩,⟨284576312,284667490⟩⟩,⟨⟨(-19746979061),(-19746909990)⟩,⟨5276782139,5276851210⟩⟩,⟨⟨(-13443172885),(-13443120538)⟩,⟨7534515894,7534568241⟩⟩,⟨⟨(-8429773262),(-8429733620)⟩,⟨8006254965,8006294607⟩⟩,⟨⟨(-4686790203),(-4686760019)⟩,⟨7420170054,7420200237⟩⟩]
noncomputable def trans89_r5_10 : Fin 16 → CBox := ![⟨⟨(-2063932057),(-2063909084)⟩,⟨6300530113,6300553086⟩⟩,⟨⟨(-354767424),(-354749924)⟩,⟨4999713574,4999731074⟩⟩,⟨⟨655740916,655754238⟩,⟨3735244228,3735257549⟩⟩,⟨⟨1163837138,1163847288⟩,⟨2625423332,2625433482⟩⟩,⟨⟨1333819513,1333827239⟩,⟨1720167151,1720174877⟩⟩,⟨⟨1294256836,1294262724⟩,⟨1025723757,1025729646⟩⟩,⟨⟨1139817769,1139822255⟩,⟨523233133,523237619⟩⟩,⟨⟨936004598,936008019⟩,⟨181808062,181811483⟩⟩,⟨⟨724969900,724972507⟩,⟨(-32871782),(-32869175)⟩⟩,⟨⟨531289924,531291915⟩,⟨(-153400876),(-153398885)⟩⟩,⟨⟨367078773,367080293⟩,⟨(-207959324),(-207957804)⟩⟩,⟨⟨236177372,236178535⟩,⟨(-219287566),(-219286404)⟩⟩,⟨⟨137373370,137374259⟩,⟨(-204694602),(-204693713)⟩⟩,⟨⟨66734877,66735558⟩,⟨(-176638423),(-176637742)⟩⟩,⟨⟨19201221,19201743⟩,⟨(-143561374),(-143560852)⟩⟩,⟨⟨(-10409067),(-10408665)⟩,⟨(-110777580),(-110777178)⟩⟩]
noncomputable def trans89_r5_11 : Fin 16 → CBox := ![⟨⟨(-26821224),(-26820916)⟩,⟨(-81294875),(-81294567)⟩⟩,⟨⟨(-34027814),(-34027575)⟩,⟨(-56513442),(-56513204)⟩⟩,⟨⟨(-35208528),(-35208344)⟩,⟨(-36782470),(-36782286)⟩⟩,⟨⟨(-32767659),(-32767516)⟩,⟨(-21819738),(-21819596)⟩⟩,⟨⟨(-28433262),(-28433152)⟩,⟨(-11011341),(-11011231)⟩⟩,⟨⟨(-23380583),(-23380497)⟩,⟨(-3613731),(-3613645)⟩⟩,⟨⟨(-18356443),(-18356375)⟩,⟨1119388,1119456⟩⟩,⟨⟨(-13791587),(-13791534)⟩,⟨3865060,3865113⟩⟩,⟨⟨(-9895036),(-9894995)⟩,⟨5197013,5197054⟩⟩,⟨⟨(-6728950),(-6728916)⟩,⟨5576291,5576325⟩⟩,⟨⟨(-4265176),(-4265149)⟩,⟨5356661,5356688⟩⟩,⟨⟨(-2425980),(-2425957)⟩,⟨4797807,4797830⟩⟩,⟨⟨(-1111902),(-1111884)⟩,⟨4081651,4081669⟩⟩,⟨⟨(-219707),(-219692)⟩,⟨3328853,3328868⟩⟩,⟨⟨347000,347012⟩,⟨2613871,2613884⟩⟩,⟨⟨672280,672290⟩,⟨1977775,1977786⟩⟩]
noncomputable def trans89_r5_12 : Fin 16 → CBox := ![⟨⟨825808,825818⟩,⟨1438602,1438611⟩⟩,⟨⟨862956,862965⟩,⟨999365,999373⟩⟩,⟨⟨826082,826089⟩,⟨653991,653998⟩⟩,⟨⟨746398,746405⟩,⟨391543,391549⟩⟩,⟨⟨646006,646012⟩,⟨199093,199099⟩⟩,⟨⟨539842,539847⟩,⟨63559,63564⟩⟩,⟨⟨437408,437413⟩,⟨(-27209),(-27204)⟩⟩,⟨⟨344229,344233⟩,⟨(-83867),(-83863)⟩⟩,⟨⟨263026,263031⟩,⟨(-115367),(-115362)⟩⟩,⟨⟨194638,194642⟩,⟨(-128965),(-128961)⟩⟩,⟨⟨138697,138702⟩,⟨(-130368),(-130363)⟩⟩,⟨⟨94144,94148⟩,⟨(-123928),(-123924)⟩⟩,⟨⟨59564,59568⟩,⟨(-112868),(-112863)⟩⟩,⟨⟨33433,33437⟩,⟨(-99497),(-99492)⟩⟩,⟨⟨14258,14262⟩,⟨(-85408),(-85404)⟩⟩,⟨⟨671,675⟩,⟨(-71651),(-71647)⟩⟩]
noncomputable def trans89_r5_13 : Fin 16 → CBox := ![⟨⟨(-8531),(-8528)⟩,⟨(-58863),(-58860)⟩⟩,⟨⟨(-14376),(-14372)⟩,⟨(-47396),(-47392)⟩⟩,⟨⟨(-17708),(-17704)⟩,⟨(-37395),(-37391)⟩⟩,⟨⟨(-19212),(-19208)⟩,⟨(-28868),(-28864)⟩⟩,⟨⟨(-19429),(-19426)⟩,⟨(-21740),(-21737)⟩⟩,⟨⟨(-18779),(-18776)⟩,⟨(-15889),(-15885)⟩⟩,⟨⟨(-17577),(-17573)⟩,⟨(-11165),(-11161)⟩⟩,⟨⟨(-16059),(-16055)⟩,⟨(-7412),(-7408)⟩⟩,⟨⟨(-14392),(-14389)⟩,⟨(-4482),(-4479)⟩⟩,⟨⟨(-12697),(-12694)⟩,⟨(-2236),(-2233)⟩⟩,⟨⟨(-11052),(-11049)⟩,⟨(-551),(-548)⟩⟩,⟨⟨(-9507),(-9503)⟩,⟨683,687⟩⟩,⟨⟨(-8091),(-8087)⟩,⟨1558,1562⟩⟩,⟨⟨(-6817),(-6813)⟩,⟨2151,2155⟩⟩,⟨⟨(-5688),(-5685)⟩,⟨2528,2531⟩⟩,⟨⟨(-4701),(-4697)⟩,⟨2738,2741⟩⟩]
noncomputable def trans89_r5_14 : Fin 16 → CBox := ![⟨⟨(-3846),(-3842)⟩,⟨2825,2829⟩⟩,⟨⟨(-3112),(-3109)⟩,⟨2823,2826⟩⟩,⟨⟨(-2488),(-2485)⟩,⟨2757,2760⟩⟩,⟨⟨(-1961),(-1957)⟩,⟨2648,2652⟩⟩,⟨⟨(-1519),(-1515)⟩,⟨2511,2515⟩⟩,⟨⟨(-1149),(-1146)⟩,⟨2359,2362⟩⟩,⟨⟨(-843),(-840)⟩,⟨2199,2202⟩⟩,⟨⟨(-591),(-588)⟩,⟨2038,2041⟩⟩,⟨⟨(-384),(-381)⟩,⟨1881,1884⟩⟩,⟨⟨(-216),(-213)⟩,⟨1730,1733⟩⟩,⟨⟨(-79),(-76)⟩,⟨1588,1591⟩⟩,⟨⟨31,34⟩,⟨1455,1458⟩⟩,⟨⟨119,122⟩,⟨1333,1336⟩⟩,⟨⟨188,192⟩,⟨1220,1224⟩⟩,⟨⟨243,246⟩,⟨1119,1122⟩⟩,⟨⟨286,289⟩,⟨1026,1029⟩⟩]
noncomputable def trans89_r5_15 : Fin 16 → CBox := ![⟨⟨319,322⟩,⟨943,946⟩⟩,⟨⟨344,348⟩,⟨868,871⟩⟩,⟨⟨363,366⟩,⟨802,805⟩⟩,⟨⟨377,380⟩,⟨742,746⟩⟩,⟨⟨387,390⟩,⟨690,694⟩⟩,⟨⟨393,396⟩,⟨644,647⟩⟩,⟨⟨398,401⟩,⟨604,607⟩⟩,⟨⟨400,404⟩,⟨569,572⟩⟩,⟨⟨401,405⟩,⟨539,543⟩⟩,⟨⟨403,406⟩,⟨514,517⟩⟩,⟨⟨403,406⟩,⟨493,496⟩⟩,⟨⟨402,406⟩,⟨475,479⟩⟩,⟨⟨402,405⟩,⟨462,465⟩⟩,⟨⟨401,405⟩,⟨452,455⟩⟩,⟨⟨401,404⟩,⟨445,449⟩⟩,⟨⟨401,404⟩,⟨442,445⟩⟩]
noncomputable def trans89_r5 : Fin 16 → Fin 16 → CBox := ![trans89_r5_0,trans89_r5_1,trans89_r5_2,trans89_r5_3,trans89_r5_4,trans89_r5_5,trans89_r5_6,trans89_r5_7,trans89_r5_8,trans89_r5_9,trans89_r5_10,trans89_r5_11,trans89_r5_12,trans89_r5_13,trans89_r5_14,trans89_r5_15]
noncomputable def trans89 : Fin 6 → Fin 16 → Fin 16 → CBox := ![trans89_r0,trans89_r1,trans89_r2,trans89_r3,trans89_r4,trans89_r5]
noncomputable def trans90Expr (j : Fin 6) (i k : Fin 16) : CBox := (trans89 j i k).mul (transStep j i k)
noncomputable def trans90_r0_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r0 : Fin 16 → Fin 16 → CBox := ![trans90_r0_0,trans90_r0_1,trans90_r0_2,trans90_r0_3,trans90_r0_4,trans90_r0_5,trans90_r0_6,trans90_r0_7,trans90_r0_8,trans90_r0_9,trans90_r0_10,trans90_r0_11,trans90_r0_12,trans90_r0_13,trans90_r0_14,trans90_r0_15]
noncomputable def trans90_r1_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r1 : Fin 16 → Fin 16 → CBox := ![trans90_r1_0,trans90_r1_1,trans90_r1_2,trans90_r1_3,trans90_r1_4,trans90_r1_5,trans90_r1_6,trans90_r1_7,trans90_r1_8,trans90_r1_9,trans90_r1_10,trans90_r1_11,trans90_r1_12,trans90_r1_13,trans90_r1_14,trans90_r1_15]
noncomputable def trans90_r2_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r2 : Fin 16 → Fin 16 → CBox := ![trans90_r2_0,trans90_r2_1,trans90_r2_2,trans90_r2_3,trans90_r2_4,trans90_r2_5,trans90_r2_6,trans90_r2_7,trans90_r2_8,trans90_r2_9,trans90_r2_10,trans90_r2_11,trans90_r2_12,trans90_r2_13,trans90_r2_14,trans90_r2_15]
noncomputable def trans90_r3_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r3 : Fin 16 → Fin 16 → CBox := ![trans90_r3_0,trans90_r3_1,trans90_r3_2,trans90_r3_3,trans90_r3_4,trans90_r3_5,trans90_r3_6,trans90_r3_7,trans90_r3_8,trans90_r3_9,trans90_r3_10,trans90_r3_11,trans90_r3_12,trans90_r3_13,trans90_r3_14,trans90_r3_15]
noncomputable def trans90_r4_0 : Fin 16 → CBox := ![⟨⟨(-295),(-292)⟩,⟨31,34⟩⟩,⟨⟨(-294),(-291)⟩,⟨32,35⟩⟩,⟨⟨(-291),(-288)⟩,⟨34,37⟩⟩,⟨⟨(-287),(-284)⟩,⟨36,40⟩⟩,⟨⟨(-282),(-279)⟩,⟨39,43⟩⟩,⟨⟨(-275),(-272)⟩,⟨43,46⟩⟩,⟨⟨(-267),(-264)⟩,⟨47,51⟩⟩,⟨⟨(-258),(-255)⟩,⟨52,56⟩⟩,⟨⟨(-248),(-245)⟩,⟨57,61⟩⟩,⟨⟨(-237),(-233)⟩,⟨62,66⟩⟩,⟨⟨(-225),(-221)⟩,⟨67,71⟩⟩,⟨⟨(-211),(-208)⟩,⟨72,75⟩⟩,⟨⟨(-197),(-194)⟩,⟨77,80⟩⟩,⟨⟨(-184),(-180)⟩,⟨81,84⟩⟩,⟨⟨(-169),(-166)⟩,⟨84,87⟩⟩,⟨⟨(-154),(-151)⟩,⟨87,90⟩⟩]
noncomputable def trans90_r4_1 : Fin 16 → CBox := ![⟨⟨(-139),(-136)⟩,⟨89,92⟩⟩,⟨⟨(-124),(-121)⟩,⟨90,93⟩⟩,⟨⟨(-110),(-106)⟩,⟨90,93⟩⟩,⟨⟨(-96),(-93)⟩,⟨89,92⟩⟩,⟨⟨(-82),(-79)⟩,⟨87,90⟩⟩,⟨⟨(-69),(-66)⟩,⟨84,87⟩⟩,⟨⟨(-57),(-54)⟩,⟨81,84⟩⟩,⟨⟨(-46),(-42)⟩,⟨77,80⟩⟩,⟨⟨(-35),(-32)⟩,⟨72,75⟩⟩,⟨⟨(-26),(-23)⟩,⟨67,70⟩⟩,⟨⟨(-18),(-15)⟩,⟨62,65⟩⟩,⟨⟨(-11),(-8)⟩,⟨56,59⟩⟩,⟨⟨(-5),(-2)⟩,⟨50,53⟩⟩,⟨⟨0,3⟩,⟨44,47⟩⟩,⟨⟨4,7⟩,⟨38,41⟩⟩,⟨⟨7,10⟩,⟨32,36⟩⟩]
noncomputable def trans90_r4_2 : Fin 16 → CBox := ![⟨⟨9,12⟩,⟨27,30⟩⟩,⟨⟨10,13⟩,⟨22,25⟩⟩,⟨⟨11,14⟩,⟨18,21⟩⟩,⟨⟨11,14⟩,⟨14,17⟩⟩,⟨⟨11,14⟩,⟨10,13⟩⟩,⟨⟨10,13⟩,⟨7,10⟩⟩,⟨⟨9,12⟩,⟨4,7⟩⟩,⟨⟨8,11⟩,⟨2,5⟩⟩,⟨⟨7,10⟩,⟨1,4⟩⟩,⟨⟨6,9⟩,⟨(-1),2⟩⟩,⟨⟨5,8⟩,⟨(-2),1⟩⟩,⟨⟨3,6⟩,⟨(-2),1⟩⟩,⟨⟨3,6⟩,⟨(-3),0⟩⟩,⟨⟨2,5⟩,⟨(-3),0⟩⟩,⟨⟨1,3⟩,⟨(-3),0⟩⟩,⟨⟨0,3⟩,⟨(-3),(-1)⟩⟩]
noncomputable def trans90_r4_3 : Fin 16 → CBox := ![⟨⟨0,3⟩,⟨(-3),0⟩⟩,⟨⟨(-1),2⟩,⟨(-3),0⟩⟩,⟨⟨(-1),2⟩,⟨(-3),0⟩⟩,⟨⟨(-1),2⟩,⟨(-3),0⟩⟩,⟨⟨(-1),1⟩,⟨(-2),0⟩⟩,⟨⟨(-2),1⟩,⟨(-2),0⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩]
noncomputable def trans90_r4_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans90_r4 : Fin 16 → Fin 16 → CBox := ![trans90_r4_0,trans90_r4_1,trans90_r4_2,trans90_r4_3,trans90_r4_4,trans90_r4_5,trans90_r4_6,trans90_r4_7,trans90_r4_8,trans90_r4_9,trans90_r4_10,trans90_r4_11,trans90_r4_12,trans90_r4_13,trans90_r4_14,trans90_r4_15]
noncomputable def trans90_r5_0 : Fin 16 → CBox := ![⟨⟨(-7385749337068216262861),(-7385748129295858444319)⟩,⟨45155486812778148349060,45155488020550506167605⟩⟩,⟨⟨(-7231984137933644058436),(-7231982932309192453729)⟩,⟨45050207474995611383209,45050208680620062987919⟩⟩,⟨⟨(-6926695763035617812062),(-6926694561698000594335)⟩,⟨44839186487592725117604,44839187688930342335333⟩⟩,⟨⟨(-6474342907986976060982),(-6474341713053064020209)⟩,⟨44521538942909168286359,44521540137843080327135⟩⟩,⟨⟨(-5881549931200748414380),(-5881548744754596676240)⟩,⟨44096035439674339799143,44096036626120491537286⟩⟩,⟨⟨(-5157029615272702876485),(-5157028439354973950821)⟩,⟨43561215938588710494176,43561217114506439419841⟩⟩,⟨⟨(-4311478949316372528831),(-4311477785914235697093)⟩,⟨42915535489645651921199,42915536653047788752938⟩⟩,⟨⟨(-3357447124764361652622),(-3357445975801618434947)⟩,⟨42157536783303408039300,42157537932266151256976⟩⟩,⟨⟨(-2309175031032110680298),(-2309173898360192879895)⟩,⟨41286043423465191728328,41286044556137109528730⟩⟩,⟨⟨(-1182405804479410399566),(-1182404689868368834002)⟩,⟨40300366908880153036233,40300368023491194601796⟩⟩,⟨⟨5833564093349939510,5834658962754898565⟩,⟨39200519572453860157622,39200520667323265116676⟩⟩,⟨⟨1237478921218255426795,1237479994854151905460⟩,⟨37987425196296019875447,37987426269931916354108⟩⟩,⟨⟨2493702489572445254483,2493703540496975051381⟩,⟨36663118724468876079622,36663119775393405876516⟩⟩,⟨⟨3755210841228898427744,3755211868072921351507⟩,⟨35230926461088519800768,35230927487932542724527⟩⟩,⟨⟨5002563820606545954577,5002564822112494548280⟩,⟨33695618393478480007208,33695619394984428600905⟩⟩,⟨⟨6216509792357385516180,6216510767385767102942⟩,⟨32063524830704765889219,32063525805733147475975⟩⟩]
noncomputable def trans90_r5_1 : Fin 16 → CBox := ![⟨⟨7378331440564818284602,7378332388094248354979⟩,⟨30342610406044248253766,30342611353573678324136⟩⟩,⟨⟨8470195250276970780969,8470196169410642363118⟩,⟨28542499651974570547487,28542500571108242129627⟩⟩,⟨⟨9475496828945934704468,9475497718908184542639⟩,⟨26674449801472369866464,26674450691434619704627⟩⟩,⟨⟨10379193442467007557017,10379194302609240391180⟩,⟨24751268168708397680614,24751269028850630514768⟩⟩,⟨⟨11168114614236758648528,11168115444030978883728⟩,⟨22787173370475267281591,22787174200269487516781⟩⟩,⟨⟨11831241424748877260876,11831242223794373347404⟩,⟨20797601707305082150517,20797602506350578237037⟩⟩,⟨⟨12359945301803566453537,12359946069815876784457⟩,⟨18798962158017342588005,18798962926029652918916⟩⟩,⟨⟨12748177640259221094483,12748178377079768385043⟩,⟨16808345569931353049235,16808346306751900339788⟩⟩,⟨⟨12992602550515920013882,12992603256095076860495⟩,⟨14843195658432204059791,14843196364011360906397⟩⟩,⟨⟨13092666400352787161754,13092667074755984945540⟩,⟨12920951268882406725400,12920951943285604509180⟩⟩,⟨⟨13050599557396338913807,13050600200788636785291⟩,⟨11058670907465231223675,11058671550857529095153⟩⟩,⟨⟨12871347807929190547621,12871348420583414691812⟩,⟨9272651727223080330321,9272652339877304474507⟩⟩,⟨⟨12562433249458630849469,12562433831735152905280⟩,⟨7578055885325803005246,7578056467602325061053⟩⟩,⟨⟨12133746936780223173506,12133747489155812193343⟩,⟨5988557407442361364600,5988557959817950384435⟩⟩,⟨⟨11597278096776215084616,11597278619823827273222⟩,⟨4516022367303465101132,4516022890351077289736⟩⟩,⟨⟨10966787196909918987514,10966787691242759218210⟩,⟨3170234300741887268834,3170234795074727499529⟩⟩]
noncomputable def trans90_r5_2 : Fin 16 → CBox := ![⟨⟨10257432433977753864089,10257432900268269640230⟩,⟨1958675339263447699785,1958675805553963475925⟩⟩,⟨⟨9485361182875677175457,9485361621870558312685⟩,⟨886371612727281836320,886372051722162973547⟩⟩,⟨⟨8667279498997217127687,8667279911488036210741⟩,⟨(-44190893744816819811),(-44190481253997736756)⟩⟩,⟨⟨7820013809025121324805,7820014195860882189606⟩,⟨(-833076537991165842735),(-833076151155404977932)⟩⟩,⟨⟨6960079383013335564360,6960079745075671712743⟩,⟨(-1482835687553250703432),(-1482835325490914555047)⟩⟩,⟨⟨6103270013514209002118,6103270351747315545021⟩,⟨(-1998368246231471128241),(-1998367907998364585336)⟩⟩,⟨⟨5264282526479553700360,5264282841821740043276⟩,⟨(-2386720338092107158462),(-2386720022749920815543)⟩⟩,⟨⟨4456388337936953794498,4456388631358244332573⟩,⟨(-2656822137093995740747),(-2656821843672705202670)⟩⟩,⟨⟨3691162310398752805969,3691162582871169670864⟩,⟨(-2819177167072579007931),(-2819176894600162143035)⟩⟩,⟨⟨2978276743104010479877,2978276995629321789622⟩,⟨(-2885515260424332609725),(-2885515007899021299978)⟩⟩,⟨⟨2325365569775076829598,2325365803337048376842⟩,⟨(-2868422657009139959645),(-2868422423447168412400)⟩⟩,⟨⟨1737960873868040821583,1737961089458221278212⟩,⟨(-2780963383091576455480),(-2780963167501395998851)⟩⟩,⟨⟨1219500816292150811201,1219501014884763517161⟩,⟨(-2636306041895723070327),(-2636305843303110364366)⟩⟩,⟨⟨771405157462600365992,771405340029307183956⟩,⟨(-2447369480334090347632),(-2447369297767383529668)⟩⟩,⟨⟨393211893488883840012,393212060974047880163⟩,⟨(-2226499513587114847024),(-2226499346101950806873)⟩⟩,⟨⟨82766247460242833232,82766400797027201584⟩,⟨(-1985187069631384330853),(-1985186916294599962501)⟩⟩]
noncomputable def trans90_r5_3 : Fin 16 → CBox := ![⟨⟨(-163548528616536341841),(-163548388530090558631)⟩,⟨(-1733835866823552490595),(-1733835726737106707386)⟩⟩,⟨⟨(-350550298855914924734),(-350550171136221580520)⟩,⟨(-1481585190503467841365),(-1481585062783774497152)⟩⟩,⟨⟨(-483979488708143319940),(-483979372511864215544)⟩,⟨(-1236190633443230501365),(-1236190517246951396971)⟩⟩,⟨⟨(-570215154380530960872),(-570215048886635579515)⟩,⟨(-1003962960204435611850),(-1003962854710540230493)⟩⟩,⟨⟨(-615997374689498142324),(-615997279119820099647)⟩,⟨(-789762691366582093386),(-789762595796904050710)⟩⟩,⟨⟨(-628166504423257839966),(-628166418023756564119)⟩,⟨(-597045712100801435660),(-597045625701300159814)⟩⟩,⟨⟨(-613428226479164558425),(-613428148540360110542)⟩,⟨(-427953299596797618883),(-427953221657993171000)⟩⟩,⟨⟨(-578151409341845340975),(-578151339182721843239)⟩,⟨(-283438517750394087248),(-283438447591270589512)⟩⟩,⟨⟨(-528203643042173868117),(-528203580026398982295)⟩,⟨(-163419994422187407369),(-163419931406412521547)⟩⟩,⟨⟨(-468827122728988761412),(-468827066247929556224)⟩,⟨(-66953693182413404268),(-66953636701354199080)⟩⟩,⟨⟨(-404555401376115081686),(-404555350850050943576)⟩,⟨7586599616499425618,7586650142563563727⟩⟩,⟨⟨(-339169557881172525472),(-339169512675914681161)⟩,⟨62328776583164596842,62328821788422441153⟩⟩,⟨⟨(-275690619653190266990),(-275690579299012012672)⟩,⟨99729635349300968703,99729675703479223021⟩⟩,⟨⟨(-216403713741684777699),(-216403677793432861705)⟩,⟨122416290937959088865,122416326886211004860⟩⟩,⟨⟨(-162908440041267236596),(-162908408089914123899)⟩,⟨133046762509081072146,133046794460434184843⟩⟩,⟨⟨(-116189385413276410476),(-116189357074635006477)⟩,⟨134193149384704670010,134193177723346074009⟩⟩]
noncomputable def trans90_r5_4 : Fin 16 → CBox := ![⟨⟨(-76700515831465912844),(-76700490754718996651)⟩,⟨128249243528353134341,128249268605100050534⟩⟩,⟨⟨(-44457363579683595885),(-44457341436138921573)⟩,⟨117362952380368065002,117362974523912739314⟩⟩,⟨⟨(-19131414645443198469),(-19131395136858078556)⟩,⟨103392603460740557912,103392622969325677824⟩⟩,⟨⟨(-141831669712526374),(-141814519279710259)⟩,⟨87885126434322763701,87885143584755579817⟩⟩,⟨⟨13259454519338092714,13259469561469265378⟩,⟨72073295075928534901,72073310118059707566⟩⟩,⟨⟨21912262573326278601,21912275738373662575⟩,⟨56888674709840424477,56888687874887808451⟩⟩,⟨⟨26684257423416150096,26684268918797843976⟩,⟨42986654982356324292,42986666477738018172⟩⟩,⟨⟨28419633734158446913,28419643750125597421⟩,⟨30779930523209183047,30779940539176333556⟩⟩,⟨⟨27900529381318128616,27900538087670949835⟩,⟨20476987579286565254,20476996285639386473⟩⟩,⟨⟨25820584904424942702,25820592456379261367⟩,⟨12122518016955557877,12122525568909876542⟩⟩,⟨⟨22769498247426449897,22769504782812121134⟩,⟨5637163872751333973,5637170408137005210⟩⟩,⟨⟨19227027531497475538,19227033175105452815⟩,⟨854545780965645825,854551424573623102⟩⟩,⟨⟨15564664674379488916,15564669536111340790⟩,⟨(-2445899486618074593),(-2445894624886222720)⟩⟩,⟨⟨12053124890388047383,12053129070102707587⟩,⟨(-4511194241747440343),(-4511190062032780139)⟩⟩,⟨⟨8873849155455774103,8873852740382923544⟩,⟨(-5592628279781228072),(-5592624694854078631)⟩⟩,⟨⟨6132870936566108578,6132874004737654494⟩,⟨(-5929094312876282894),(-5929091244704736977)⟩⟩]
noncomputable def trans90_r5_5 : Fin 16 → CBox := ![⟨⟨3875625174354089265,3875627793801313178⟩,⟨(-5735606467538282243),(-5735603848091058330)⟩⟩,⟨⟨2101547132700231733,2101549364501594083⟩,⟨(-5196414038413015677),(-5196411806611653327)⟩⟩,⟨⟨777594432748075979,777596330175976731⟩,⟨(-4461970247667532805),(-4461968350239632053)⟩⟩,⟨⟨(-149895567508113024),(-149893957815491891)⟩,⟨(-3648946215254733744),(-3648944605562112612)⟩⟩,⟨⟨(-745346666475414730),(-745345304266691124)⟩,⟨(-2842480791023635265),(-2842479428814911659)⟩⟩,⟨⟨(-1076199432266486821),(-1076198281860927167)⟩,⟨(-2099912050850058370),(-2099910900444498716)⟩⟩,⟨⟨(-1207224891318289337),(-1207223922159929361)⟩,⟨(-1455329946649089467),(-1455328977490729491)⟩⟩,⟨⟨(-1196712931975712461),(-1196712117242514420)⟩,⟨(-924406319690961972),(-924405504957763930)⟩⟩,⟨⟨(-1094269991635778104),(-1094269308441163470)⟩,⟨(-509084372908626933),(-509083689714012300)⟩⟩,⟨⟨(-939918502873664746),(-939917930801770891)⟩,⟨(-201833368954912679),(-201832796883018823)⟩⟩,⟨⟨(-764181762338210189),(-764181284422090067)⟩,⟨10712864083775348,10713341999895470⟩⟩,⟨⟨(-588854722487691170),(-588854324066386415)⟩,⟨144818793545441899,144819191966746654⟩⟩,⟨⟨(-428195844886722493),(-428195513569962079)⟩,⟨217420011652315769,217420342969076183⟩⟩,⟨⟨(-290320331262096317),(-290320056299447032)⟩,⟨244558471646347594,244558746608996879⟩⟩,⟨⟨(-178624439850638441),(-178624212218193458)⟩,⟨240395789032683846,240396016665128829⟩⟩,⟨⟨(-93119190573825745),(-93119002476696646)⟩,⟨216700517342671160,216700705439800258⟩⟩]
noncomputable def trans90_r5_6 : Fin 16 → CBox := ![⟨⟨(-31595901776197924),(-31595746736187988)⟩,⟨182699491959546017,182699646999555953⟩⟩,⟨⟨9416619819432747,9416747363956401⟩,⟨145188017450723609,145188144995247263⟩⟩,⟨⟨33913931425011472,33914036097074479⟩,⟨108805494634203253,108805599306266259⟩⟩,⟨⟨45886103885113830,45886189615364167⟩,⟨76398997237522516,76399082967772853⟩⟩,⟨⟨48971463191662483,48971533232105814⟩,⟨49414788669110176,49414858709553506⟩⟩,⟨⟨46261684347751754,46261741460636616⟩,⟨28274866762438319,28274923875323181⟩⟩,⟨⟨40223595384090988,40223641842099356⟩,⟨12710994299498503,12711040757506872⟩⟩,⟨⟨32704408539158335,32704446256800754⟩,⟨2041511752027866,2041549469670285⟩⟩,⟨⟨24990929479707650,24990960065833898⟩,⟨(-4613798934984461),(-4613768348858213)⟩⟩,⟨⟨17898481862473835,17898506631959220⟩,⟨(-8178406292228512),(-8178381522743127)⟩⟩,⟨⟨11870927584398691,11870947595207959⟩,⟨(-9516334802293339),(-9516314791484072)⟩⟩,⟨⟨7078603075451458,7078619211756759⟩,⟨(-9372747414420419),(-9372731278115118)⟩⟩,⟨⟨3505797009938392,3505809989949410⟩,⟨(-8347742433171826),(-8347729453160807)⟩⟩,⟨⟨1023330027381969,1023340450439752⟩,⟨(-6893758464978780),(-6893748041920997)⟩⟩,⟨⟨(-555213663280504),(-555205313141791)⟩,⟨(-5328180041132356),(-5328171690993644)⟩⟩,⟨⟨(-1432972124554250),(-1432965446446980)⟩,⟨(-3854313352023866),(-3854306673916596)⟩⟩]
noncomputable def trans90_r5_7 : Fin 16 → CBox := ![⟨⟨(-1803092735004930),(-1803087407169260)⟩,⟨(-2585575348490888),(-2585570020655218)⟩⟩,⟨⟨(-1833262773271322),(-1833258529160519)⟩,⟨(-1569315518654540),(-1569311274543738)⟩⟩,⟨⟨(-1658765173531883),(-1658761799835449)⟩,⟨(-808048136808638),(-808044763112204)⟩⟩,⟨⟨(-1381507176716134),(-1381504499389325)⟩,⟨(-276957242037777),(-276954564710968)⟩⟩,⟨⟨(-1072828996270301),(-1072826876526992)⟩,⟨62663102872033,62665222615342⟩⟩,⟨⟨(-778346767918956),(-778345092166590)⟩,⟨253832191532944,253833867285309⟩⟩,⟨⟨(-523541625634037),(-523540303839966)⟩,⟨337651233150006,337652554944078⟩⟩,⟨⟨(-319224313023586),(-319223272037722)⟩,⟨349753493308449,349754534294313⟩⟩,⟨⟨(-166354031057367),(-166353212480778)⟩,⟨318750768514616,318751587091205⟩⟩,⟨⟨(-59960550432085),(-59959907444016)⟩,⟨266048835803913,266049478791982⟩⟩,⟨⟨7888638203910,7889142178295⟩,⟨206505996008174,206506499982559⟩⟩,⟨⟨46010051610167,46010446068092⟩,⟨149526609631997,149527004089922⟩⟩,⟨⟨62779923957190,62780232013989⟩,⟨100296878494603,100297186551402⟩⟩,⟨⟨65401654639376,65401894942747⟩,⟨60971612470639,60971852774010⟩⟩,⟨⟨59603741450572,59603928518154⟩,⟨31702798807621,31702985875203⟩⟩,⟨⟨49625073879432,49625219320373⟩,⟨11462111404076,11462256845018⟩⟩]
noncomputable def trans90_r5_8 : Fin 16 → CBox := ![⟨⟨38371015809533,38371128651305⟩,⟨(-1348458442964),(-1348345601192)⟩⟩,⟨⟨27652413411279,27652500917679⟩,⟨(-8477904939395),(-8477817432995)⟩⟩,⟨⟨18446496709814,18446564436638⟩,⟨(-11566367102732),(-11566299375908)⟩⟩,⟨⟨11141355482389,11141407842659⟩,⟨(-12006970217488),(-12006917857218)⟩⟩,⟨⟨5743387986691,5743428386171⟩,⟨(-10893917434494),(-10893877035014)⟩⟩,⟨⟨2039869101674,2039900244682⟩,⟨(-9026420655256),(-9026389512249)⟩⟩,⟨⟨(-282846418418),(-282822448778)⟩,⟨(-6944446660673),(-6944422691034)⟩⟩,⟨⟨(-1560138324096),(-1560119890738)⟩,⟨(-4978722798680),(-4978704365322)⟩⟩,⟨⟨(-2101401388551),(-2101387240107)⟩,⟨(-3303220092729),(-3303205944285)⟩⟩,⟨⟨(-2165828593078),(-2165817740719)⟩,⟨(-1983036956612),(-1983026104253)⟩⟩,⟨⟨(-1954412468494),(-1954404156777)⟩,⟨(-1014144706513),(-1014136394796)⟩⟩,⟨⟨(-1612115156875),(-1612108795664)⟩,⟨(-353906924543),(-353900563332)⟩⟩,⟨⟨(-1235570116928),(-1235565256972)⟩,⟨57179940041,57184799997⟩⟩,⟨⟨(-883028789455),(-883025077938)⟩,⟨281248896005,281252607521⟩⟩,⟨⟨(-584421455723),(-584418625607)⟩,⟨374727579993,374730410109⟩⟩,⟨⟨(-350310406975),(-350308249977)⟩,⟨384308739357,384310896354⟩⟩]
noncomputable def trans90_r5_9 : Fin 16 → CBox := ![⟨⟨(-179173693561),(-179172052302)⟩,⟨345817860435,345819501694⟩⟩,⟨⟨(-62898316494),(-62897067911)⟩,⟨284842922194,284844170778⟩⟩,⟨⟨9374903478,9375852051⟩,⟨218279834889,218280783462⟩⟩,⟨⟨48780726094,48781446518⟩,⟨156209976863,156210697286⟩⟩,⟨⟨65317460471,65318006830⟩,⟨103743380435,103743926794⟩⟩,⟨⟨67191841530,67192255866⟩,⟨62626476352,62626890688⟩⟩,⟨⟨60662894700,60663208541⟩,⟨32529867445,32530181286⟩⟩,⟨⟨50181975132,50182212832⟩,⟨12006790451,12007028151⟩⟩,⟨⟨38681069312,38681249105⟩,⟨(-844000012),(-843820219)⟩⟩,⟨⟨27909615342,27909751370⟩,⟨(-7957241124),(-7957105096)⟩⟩,⟨⟨18758759684,18758862500⟩,⟨(-11063679028),(-11063576213)⟩⟩,⟨⟨11540683153,11540760875⟩,⟨(-11582063779),(-11581986057)⟩⟩,⟨⟨6210392771,6210451464⟩,⟨(-10595434154),(-10595375462)⟩⟩,⟨⟨2529798582,2529842923⟩,⟨(-8876778571),(-8876734230)⟩⟩,⟨⟨180777244,180810717⟩,⟨(-6938980924),(-6938947450)⟩⟩,⟨⟨(-1163081404),(-1163055998)⟩,⟨(-5092360587),(-5092335180)⟩⟩]
noncomputable def trans90_r5_10 : Fin 16 → CBox := ![⟨⟨(-1795849280),(-1795830004)⟩,⟨(-3499719852),(-3499700575)⟩⟩,⟨⟨(-1960498599),(-1960483961)⟩,⟨(-2223642032),(-2223627394)⟩⟩,⟨⟨(-1844354018),(-1844342910)⟩,⟨(-1264054995),(-1264043887)⟩⟩,⟨⟨(-1582897596),(-1582889159)⟩,⟨(-586107011),(-586098574)⟩⟩,⟨⟨(-1267735657),(-1267729255)⟩,⟨(-139507933),(-139501531)⟩⟩,⟨⟨(-955945170),(-955940306)⟩,⟨129040434,129045298⟩⟩,⟨⟨(-679113781),(-679110086)⟩,⟨268634559,268638253⟩⟩,⟨⟨(-451184858),(-451182050)⟩,⟨320650996,320653805⟩⟩,⟨⟨(-274757796),(-274755663)⟩,⟨317657650,317659784⟩⟩,⟨⟨(-145828913),(-145827289)⟩,⟨283784706,283786331⟩⟩,⟨⟨(-57142727),(-57141491)⟩,⟨235857541,235858777⟩⟩,⟨⟨(-404464),(-403521)⟩,⟨184822899,184823842⟩⟩,⟨⟨32380118,32380838⟩,⟨137178452,137179172⟩⟩,⟨⟨48193578,48194128⟩,⟨96246534,96247084⟩⟩,⟨⟨52720277,52720697⟩,⟨63222291,63222711⟩⟩,⟨⟨50325369,50325691⟩,⟨37983102,37983425⟩⟩]
noncomputable def trans90_r5_11 : Fin 16 → CBox := ![⟨⟨44182662,44182909⟩,⟨19678524,19678771⟩⟩,⟨⟨36470964,36471155⟩,⟨7135475,7135666⟩⟩,⟨⟨28587323,28587470⟩,⟨(-882073),(-881926)⟩⟩,⟨⟨21346982,21347096⟩,⟨(-5521497),(-5521383)⟩⟩,⟨⟨15154908,15154996⟩,⟨(-7765790),(-7765702)⟩⟩,⟨⟨10143608,10143677⟩,⟨(-8407854),(-8407785)⟩⟩,⟨⟨6277935,6277989⟩,⟨(-8055215),(-8055161)⟩⟩,⟨⟨3430735,3430778⟩,⟨(-7151196),(-7151154)⟩⟩,⟨⟨1434556,1434589⟩,⟨(-6003081),(-6003048)⟩⟩,⟨⟨114752,114779⟩,⟨(-4811331),(-4811303)⟩⟩,⟨⟨(-691093),(-691071)⟩,⟨(-3696455),(-3696433)⟩⟩,⟨⟨(-1123355),(-1123336)⟩,⟨(-2721916),(-2721897)⟩⟩,⟨⟨(-1296884),(-1296869)⟩,⟨(-1912533),(-1912518)⟩⟩,⟨⟨(-1301434),(-1301422)⟩,⟨(-1268590),(-1268578)⟩⟩,⟨⟨(-1204231),(-1204220)⟩,⟨(-776146),(-776136)⟩⟩,⟨⟨(-1053510),(-1053501)⟩,⟨(-414240),(-414231)⟩⟩]
noncomputable def trans90_r5_12 : Fin 16 → CBox := ![⟨⟨(-882271),(-882263)⟩,⟨(-159648),(-159640)⟩⟩,⟨⟨(-711794),(-711787)⟩,⟨10183,10190⟩⟩,⟨⟨(-554707),(-554700)⟩,⟨115504,115511⟩⟩,⟨⟨(-417502),(-417497)⟩,⟨173531,173537⟩⟩,⟨⟨(-302535),(-302529)⟩,⟨198273,198279⟩⟩,⟨⟨(-209521),(-209516)⟩,⟨200717,200722⟩⟩,⟨⟨(-136641),(-136636)⟩,⟨189180,189185⟩⟩,⟨⟨(-81302),(-81298)⟩,⟨169744,169748⟩⟩,⟨⟨(-40654),(-40649)⟩,⟨146684,146689⟩⟩,⟨⟨(-11908),(-11904)⟩,⟨122876,122880⟩⟩,⟨⟨7480,7485⟩,⟨100132,100137⟩⟩,⟨⟨19719,19723⟩,⟨79502,79506⟩⟩,⟨⟨26655,26659⟩,⟨61489,61493⟩⟩,⟨⟨29784,29788⟩,⟨46235,46240⟩⟩,⟨⟨30285,30289⟩,⟨33650,33654⟩⟩,⟨⟨29064,29068⟩,⟨23511,23515⟩⟩]
noncomputable def trans90_r5_13 : Fin 16 → CBox := ![⟨⟨26793,26796⟩,⟨15524,15527⟩⟩,⟨⟨23963,23967⟩,⟨9373,9377⟩⟩,⟨⟨20919,20923⟩,⟨4753,4757⟩⟩,⟨⟨17890,17894⟩,⟨1376,1380⟩⟩,⟨⟨15024,15027⟩,⟨(-1007),(-1004)⟩⟩,⟨⟨12406,12410⟩,⟨(-2616),(-2613)⟩⟩,⟨⟨10078,10082⟩,⟨(-3631),(-3627)⟩⟩,⟨⟨8052,8056⟩,⟨(-4201),(-4197)⟩⟩,⟨⟨6321,6324⟩,⟨(-4444),(-4441)⟩⟩,⟨⟨4863,4867⟩,⟨(-4458),(-4455)⟩⟩,⟨⟨3654,3657⟩,⟨(-4313),(-4310)⟩⟩,⟨⟨2663,2667⟩,⟨(-4067),(-4063)⟩⟩,⟨⟨1862,1866⟩,⟨(-3760),(-3756)⟩⟩,⟨⟨1222,1226⟩,⟨(-3423),(-3419)⟩⟩,⟨⟨718,721⟩,⟨(-3078),(-3075)⟩⟩,⟨⟨326,330⟩,⟨(-2739),(-2736)⟩⟩]
noncomputable def trans90_r5_14 : Fin 16 → CBox := ![⟨⟨27,30⟩,⟨(-2417),(-2413)⟩⟩,⟨⟨(-198),(-195)⟩,⟨(-2116),(-2113)⟩⟩,⟨⟨(-362),(-359)⟩,⟨(-1841),(-1838)⟩⟩,⟨⟨(-480),(-476)⟩,⟨(-1593),(-1589)⟩⟩,⟨⟨(-558),(-555)⟩,⟨(-1371),(-1367)⟩⟩,⟨⟨(-608),(-605)⟩,⟨(-1173),(-1170)⟩⟩,⟨⟨(-636),(-633)⟩,⟨(-1000),(-997)⟩⟩,⟨⟨(-647),(-644)⟩,⟨(-849),(-846)⟩⟩,⟨⟨(-645),(-642)⟩,⟨(-717),(-714)⟩⟩,⟨⟨(-634),(-631)⟩,⟨(-603),(-600)⟩⟩,⟨⟨(-618),(-615)⟩,⟨(-505),(-502)⟩⟩,⟨⟨(-597),(-594)⟩,⟨(-420),(-417)⟩⟩,⟨⟨(-573),(-570)⟩,⟨(-348),(-345)⟩⟩,⟨⟨(-549),(-545)⟩,⟨(-286),(-282)⟩⟩,⟨⟨(-524),(-520)⟩,⟨(-233),(-230)⟩⟩,⟨⟨(-499),(-496)⟩,⟨(-188),(-185)⟩⟩]
noncomputable def trans90_r5_15 : Fin 16 → CBox := ![⟨⟨(-475),(-472)⟩,⟨(-150),(-147)⟩⟩,⟨⟨(-452),(-449)⟩,⟨(-118),(-114)⟩⟩,⟨⟨(-431),(-427)⟩,⟨(-91),(-88)⟩⟩,⟨⟨(-411),(-407)⟩,⟨(-67),(-64)⟩⟩,⟨⟨(-393),(-389)⟩,⟨(-48),(-45)⟩⟩,⟨⟨(-375),(-372)⟩,⟨(-32),(-29)⟩⟩,⟨⟨(-361),(-358)⟩,⟨(-18),(-15)⟩⟩,⟨⟨(-347),(-344)⟩,⟨(-7),(-3)⟩⟩,⟨⟨(-336),(-332)⟩,⟨2,6⟩⟩,⟨⟨(-326),(-323)⟩,⟨11,14⟩⟩,⟨⟨(-317),(-314)⟩,⟨17,20⟩⟩,⟨⟨(-310),(-306)⟩,⟨21,25⟩⟩,⟨⟨(-304),(-301)⟩,⟨25,29⟩⟩,⟨⟨(-300),(-297)⟩,⟨28,31⟩⟩,⟨⟨(-298),(-294)⟩,⟨30,33⟩⟩,⟨⟨(-296),(-293)⟩,⟨31,34⟩⟩]
noncomputable def trans90_r5 : Fin 16 → Fin 16 → CBox := ![trans90_r5_0,trans90_r5_1,trans90_r5_2,trans90_r5_3,trans90_r5_4,trans90_r5_5,trans90_r5_6,trans90_r5_7,trans90_r5_8,trans90_r5_9,trans90_r5_10,trans90_r5_11,trans90_r5_12,trans90_r5_13,trans90_r5_14,trans90_r5_15]
noncomputable def trans90 : Fin 6 → Fin 16 → Fin 16 → CBox := ![trans90_r0,trans90_r1,trans90_r2,trans90_r3,trans90_r4,trans90_r5]
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual81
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

namespace SharpPlanar.Residual81
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨81,by norm_num [residues]⟩
end SharpPlanar.Residual81

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual84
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

namespace SharpPlanar.Residual84
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨84,by norm_num [residues]⟩
end SharpPlanar.Residual84

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual85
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

namespace SharpPlanar.Residual85
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨85,by norm_num [residues]⟩
end SharpPlanar.Residual85

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual87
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

namespace SharpPlanar.Residual87
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨87,by norm_num [residues]⟩
end SharpPlanar.Residual87

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual88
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

namespace SharpPlanar.Residual88
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨88,by norm_num [residues]⟩
end SharpPlanar.Residual88

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual9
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

namespace SharpPlanar.Residual9
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨9,by norm_num [residues]⟩
end SharpPlanar.Residual9

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TransformedPowers100
attribute [-instance] _root_.OAI.SharpPlanar.IntegerIntervals.instDecidableSqNormCheck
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
noncomputable def trans91Expr (j : Fin 6) (i k : Fin 16) : CBox := (trans90 j i k).mul (transStep j i k)
noncomputable def trans92_r0_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r0 : Fin 16 → Fin 16 → CBox := ![trans92_r0_0,trans92_r0_1,trans92_r0_2,trans92_r0_3,trans92_r0_4,trans92_r0_5,trans92_r0_6,trans92_r0_7,trans92_r0_8,trans92_r0_9,trans92_r0_10,trans92_r0_11,trans92_r0_12,trans92_r0_13,trans92_r0_14,trans92_r0_15]
noncomputable def trans92_r1_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r1 : Fin 16 → Fin 16 → CBox := ![trans92_r1_0,trans92_r1_1,trans92_r1_2,trans92_r1_3,trans92_r1_4,trans92_r1_5,trans92_r1_6,trans92_r1_7,trans92_r1_8,trans92_r1_9,trans92_r1_10,trans92_r1_11,trans92_r1_12,trans92_r1_13,trans92_r1_14,trans92_r1_15]
noncomputable def trans92_r2_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r2 : Fin 16 → Fin 16 → CBox := ![trans92_r2_0,trans92_r2_1,trans92_r2_2,trans92_r2_3,trans92_r2_4,trans92_r2_5,trans92_r2_6,trans92_r2_7,trans92_r2_8,trans92_r2_9,trans92_r2_10,trans92_r2_11,trans92_r2_12,trans92_r2_13,trans92_r2_14,trans92_r2_15]
noncomputable def trans92_r3_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r3 : Fin 16 → Fin 16 → CBox := ![trans92_r3_0,trans92_r3_1,trans92_r3_2,trans92_r3_3,trans92_r3_4,trans92_r3_5,trans92_r3_6,trans92_r3_7,trans92_r3_8,trans92_r3_9,trans92_r3_10,trans92_r3_11,trans92_r3_12,trans92_r3_13,trans92_r3_14,trans92_r3_15]
noncomputable def trans92_r4_0 : Fin 16 → CBox := ![⟨⟨28,31⟩,⟨64,67⟩⟩,⟨⟨28,31⟩,⟨64,67⟩⟩,⟨⟨29,32⟩,⟨63,66⟩⟩,⟨⟨29,32⟩,⟨62,65⟩⟩,⟨⟨29,33⟩,⟨60,64⟩⟩,⟨⟨30,33⟩,⟨59,62⟩⟩,⟨⟨30,33⟩,⟨56,59⟩⟩,⟨⟨31,34⟩,⟨54,57⟩⟩,⟨⟨31,34⟩,⟨51,54⟩⟩,⟨⟨31,35⟩,⟨48,51⟩⟩,⟨⟨31,35⟩,⟨44,48⟩⟩,⟨⟨31,35⟩,⟨41,44⟩⟩,⟨⟨32,35⟩,⟨37,40⟩⟩,⟨⟨31,34⟩,⟨34,37⟩⟩,⟨⟨31,34⟩,⟨30,33⟩⟩,⟨⟨31,34⟩,⟨27,30⟩⟩]
noncomputable def trans92_r4_1 : Fin 16 → CBox := ![⟨⟨30,33⟩,⟨23,26⟩⟩,⟨⟨29,32⟩,⟨19,22⟩⟩,⟨⟨27,31⟩,⟨16,19⟩⟩,⟨⟨27,30⟩,⟨13,16⟩⟩,⟨⟨25,28⟩,⟨10,13⟩⟩,⟨⟨23,26⟩,⟨7,10⟩⟩,⟨⟨22,25⟩,⟨4,7⟩⟩,⟨⟨19,22⟩,⟨2,5⟩⟩,⟨⟨17,21⟩,⟨0,3⟩⟩,⟨⟨16,19⟩,⟨(-2),1⟩⟩,⟨⟨14,17⟩,⟨(-3),0⟩⟩,⟨⟨12,15⟩,⟨(-4),(-1)⟩⟩,⟨⟨10,13⟩,⟨(-5),(-2)⟩⟩,⟨⟨9,12⟩,⟨(-5),(-2)⟩⟩,⟨⟨7,10⟩,⟨(-6),(-3)⟩⟩,⟨⟨5,9⟩,⟨(-7),(-3)⟩⟩]
noncomputable def trans92_r4_2 : Fin 16 → CBox := ![⟨⟨4,7⟩,⟨(-6),(-3)⟩⟩,⟨⟨3,6⟩,⟨(-6),(-3)⟩⟩,⟨⟨2,5⟩,⟨(-6),(-3)⟩⟩,⟨⟨1,4⟩,⟨(-5),(-2)⟩⟩,⟨⟨0,3⟩,⟨(-5),(-2)⟩⟩,⟨⟨(-1),2⟩,⟨(-5),(-2)⟩⟩,⟨⟨(-1),2⟩,⟨(-4),(-1)⟩⟩,⟨⟨(-2),1⟩,⟨(-4),(-1)⟩⟩,⟨⟨(-2),1⟩,⟨(-4),(-1)⟩⟩,⟨⟨(-2),1⟩,⟨(-3),0⟩⟩,⟨⟨(-2),1⟩,⟨(-3),0⟩⟩,⟨⟨(-2),1⟩,⟨(-2),0⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_3 : Fin 16 → CBox := ![⟨⟨(-2),1⟩,⟨(-1),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),1⟩,⟨(-2),1⟩⟩,⟨⟨(-1),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩]
noncomputable def trans92_r4_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans92_r4 : Fin 16 → Fin 16 → CBox := ![trans92_r4_0,trans92_r4_1,trans92_r4_2,trans92_r4_3,trans92_r4_4,trans92_r4_5,trans92_r4_6,trans92_r4_7,trans92_r4_8,trans92_r4_9,trans92_r4_10,trans92_r4_11,trans92_r4_12,trans92_r4_13,trans92_r4_14,trans92_r4_15]
noncomputable def trans92_r5_0 : Fin 16 → CBox := ![⟨⟨22031181448197654293870,22031182947249040169205⟩,⟨22415664166209938436495,22415665665261324311819⟩⟩,⟨⟨22035305276527698538952,22035306772851738096745⟩,⟨22284881165925723571009,22284882662249763128791⟩⟩,⟨⟨22042334865534285970822,22042336356415430226757⟩,⟨22024417431144672804536,22024418922025817060461⟩⟩,⟨⟨22049868561089817199248,22049870043841194180165⟩,⟨21636479698687687940340,21636481181439064921245⟩⟩,⟨⟨22054389417092098381425,22054390889069495339907⟩,⟨21124382812554524916690,21124384284531921875162⟩⟩,⟨⟨22051365964439969240455,22051367423055565135526⟩,⟨20492553281238792154822,20492554739854388049882⟩⟩,⟨⟨22035383439861448219518,22035384882596922769521⟩,⟨19746530587895905001861,19746532030631379551854⟩⟩,⟨⟨22000302780360831127918,22000304204780153660399⟩,⟨18892963538636225336221,18892964963055547868692⟩⟩,⟨⟨21939444010411135861126,21939445414172225590428⟩,⟨17939598531806049151685,17939599935567138880978⟩⟩,⟨⟨21845789980737830393966,21845791361604175552831⟩,⟨16895256399712458137037,16895257780578803295893⟩⟩,⟨⟨21712205774069771260517,21712207129920624210181⟩,⟨15769794434851023116512,15769795790701876066167⟩⟩,⟨⟨21531668494023371013385,21531669822977372757365⟩,⟨14574050379088391837624,14574051708042393581595⟩⟩,⟨⟨21297501622943680617296,21297502923142558914556⟩,⟨13319765532540243914046,13319766832739122211298⟩⟩,⟨⟨21003607699320861697851,21003608969046955988566⟩,⟨12019484724033680016813,12019485993759774307521⟩⟩,⟨⟨20644692758704098123311,20644693996384030147345⟩,⟨10686431667043918675384,10686432904723850699413⟩⟩,⟨⟨20216475830691565843581,20216477034904348783894⟩,⟨9334359176698296931956,9334360380911079872264⟩⟩]
noncomputable def trans92_r5_1 : Fin 16 → CBox := ![⟨⟨19715876821001520196400,19715877990478600748704⟩,⟨7977374814848914910656,7977375984325995462955⟩⟩,⟨⟨19141176355617112391781,19141177489250290604371⟩,⟨6629743717177925508489,6629744850811103721075⟩⟩,⟨⟨18492141643255047236282,18492142740092101333035⟩,⟨5305671588560905629543,5305672685397959726294⟩⟩,⟨⟨17770113133361785152579,17770114192613573896939⟩,⟨4019072072902364199083,4019073132154152943441⟩⟩,⟨⟨16978047709640303252613,16978048730672527681668⟩,⟨2783323849783704987598,2783324870815929416651⟩⟩,⟨⟨16120515351305727918458,16120516333646832747726⟩,⟨1611023818967963796686,1611024801309068625954⟩⟩,⟨⟨15203647590537635283244,15203648533864848132278⟩,⟨513743543472624122636,513744486799836971671⟩⟩,⟨⟨14235037655574281542131,14235038559725014098998⟩,⟨(-498203324568189686672),(-498202420417457129804)⟩⟩,⟨⟨13223593862796228686795,13223594727746789433564⟩,⟨(-1415974661710106797912),(-1415973796759546051141)⟩⟩,⟨⟨12179349544001336349838,12179350369873905696505⟩,⟨(-2232386652783372270888),(-2232385826910802924219)⟩⟩,⟨⟨11113234494648419823131,11113235281691579754916⟩,⟨(-2942066303932678680853),(-2942065516889518749065)⟩⟩,⟨⟨10036814526219569908423,10036815274817681336046⟩,⟨(-3541563080590852462689),(-3541562331992741035062)⟩⟩,⟨⟨8962007121226920788342,8962007831874778239088⟩,⟨(-4029414232116516148657),(-4029413521468658697907)⟩⟩,⟨⟨7900782344781673420067,7900783018119073965643⟩,⟨(-4406159850831496200757),(-4406159177494095655177)⟩⟩,⟨⟨6864858992663581333128,6864859629449896716660⟩,⟨(-4674305459869740360208),(-4674304823083424976673)⟩⟩,⟨⟨5865406394115990252208,5865406995161398236172⟩,⟨(-4838231860206435822681),(-4838231259161027838714)⟩⟩]
noncomputable def trans92_r5_2 : Fin 16 → CBox := ![⟨⟨4912762297674746393474,4912762863862855361092⟩,⟨(-4904054005286708723345),(-4904053439098599755725)⟩⟩,⟨⟨4016176829486092776357,4016177361791542315998⟩,⟨(-4879432714787492531188),(-4879432182482042991544)⟩⟩,⟨⟨3183591627496672220068,3183592126948862073466⟩,⟨(-4773344985358700720795),(-4773344485906510867395)⟩⟩,⟨⟨2421461948417634423786,2421462416115345744340⟩,⟨(-4595820403456984430874),(-4595819935759273110317)⟩⟩,⟨⟨1734627868048481475543,1734628305129270848428⟩,⟨(-4357652618246033754279),(-4357652181165244381393)⟩⟩,⟨⟨1126238721456766631801,1126239129132535619716⟩,⟨(-4070095909061998881324),(-4070095501386229893409)⟩⟩,⟨⟨597732750063522966961,597733129537393999688⟩,⟨(-3744557516972723715260),(-3744557137498852682533)⟩⟩,⟨⟨148871642536071447251,148871995047316813574⟩,⟨(-3392296563085497544616),(-3392296210574252178293)⟩⟩,⟨⟨(-222172609076985787044),(-222172282289132805791)⟩,⟨(-3024140030730084887661),(-3024139703942231906408)⟩⟩,⟨⟨(-518683253491940591045),(-518682951155379336425)⟩,⟨(-2650225458662606226770),(-2650225156326044972151)⟩⟩,⟨⟨(-745223337035685156057),(-745223057903066008576)⟩,⟨(-2279778716733052355361),(-2279778437600433207881)⟩⟩,⟨⟨(-907427446310083243384),(-907427189128198139003)⟩,⟨(-1920933581599072677923),(-1920933324417187573542)⟩⟩,⟨⟨(-1011769954130124932713),(-1011769717670175314707)⟩,⟨(-1580597885005336488623),(-1580597648545386870617)⟩⟩,⟨⟨(-1065319760388261832731),(-1065319543428459082590)⟩,⟨(-1264368877242368129102),(-1264368660282565378961)⟩⟩,⟨⟨(-1075491694736742377418),(-1075491496091922185020)⟩,⟨(-976498247869015943519),(-976498049224195751121)⟩⟩,⟨⟨(-1049804426692883015593),(-1049804245195486513503)⟩,⟨(-719905093947673551619),(-719904912450277049529)⟩⟩]
noncomputable def trans92_r5_3 : Fin 16 → CBox := ![⟨⟨(-995653940557898131885),(-995653775086408386257)⟩,⟨(-496233135925976274925),(-496232970454486529296)⟩⟩,⟨⟨(-920110435312202593264),(-920110284766718914250)⟩,⟨(-305946755766115484534),(-305946605220631805520)⟩⟩,⟨⟨(-829744982456334771913),(-829744845789036811448)⟩,⟨(-148459054157057775010),(-148458917489759814546)⟩⟩,⟨⟨(-730490515359559456970),(-730490391553504554517)⟩,⟨(-22284155240510269425),(-22284031434455366972)⟩⟩,⟨⟨(-627539838598191743953),(-627539726691405987039)⟩,⟨74794538355606578065,74794650262392334979⟩⟩,⟨⟨(-525281446361608748635),(-525281345424983465898)⟩,⟨145548513173072827001,145548614109698109739⟩⟩,⟨⟨(-427272130841322478047),(-427272040002402337155)⟩,⟨193128756164207425868,193128847003127566761⟩⟩,⟨⟨(-336243740720878701688),(-336243659144876187929)⟩,⟨220898095774939515480,220898177350942029239⟩⟩,⟨⟨(-254140094330351777028),(-254140021238850409000)⟩,⟨232277509554790287324,232277582646291655352⟩⟩,⟨⟨(-182179019885329633537),(-182178954536321623962)⟩,⟨230611351946864785866,230611417295872795441⟩⟩,⟨⟨(-120933819535273405381),(-120933761224424539133)⟩,⟨219055031206798980620,219055089517647846867⟩⟩,⟨⟨(-70428144405146125206),(-70428092369653295191)⟩,⟨200487190866865840046,200487242902358670061⟩⟩,⟨⟨(-30238309103802731601),(-30238262774571621859)⟩,⟨177447018961786060435,177447065291017170178⟩⟩,⟨⟨402567332466959279,402608492830328576⟩,⟨152095995025482025449,152096036185845394746⟩⟩,⟨⟨22503587139556149577,22503623623723145659⟩,⟨126202258986377045306,126202295470544041388⟩⟩,⟨⟨37222437589036790794,37222469858134547947⟩,⟨101144890131725773323,101144922400823530477⟩⟩]
noncomputable def trans92_r5_4 : Fin 16 → CBox := ![⟨⟨45782315575075720397,45782344049202673539⟩,⟨77934749846859435899,77934778320986389042⟩⟩,⟨⟨49401629586573486489,49401654657855369378⟩,⟨57248174597350998572,57248199668632881461⟩⟩,⟨⟨49237700501809076605,49237722525193065847⟩,⟨39469696328234394710,39469718351618383952⟩⟩,⟨⟨46344757388980727200,46344776692695880918⟩,⟨24740089753416659546,24740109057131813263⟩⟩,⟨⟨41645717032657907018,41645733912226291255⟩,⟨13006362190767862185,13006379070336246422⟩⟩,⟨⟨35916579756736197951,35916594484578068411⟩,⟨4070765192436352499,4070779920278222959⟩⟩,⟨⟨29781788919196880322,29781801739058395579⟩,⟨(-2363531467214003015),(-2363518647352487758)⟩⟩,⟨⟨23718592200148205946,23718603334747081690⟩,⟨(-6651853890266127617),(-6651842755667251874)⟩⟩,⟨⟨18068302335541413628,18068311983116278133⟩,⟨(-9173665768207317208),(-9173656120632452704)⟩⟩,⟨⟨13052365227320689552,13052373568354703737⟩,⟨(-10305004019930033748),(-10304995678896019562)⟩⟩,⟨⟨8791279108962132090,8791286303266549619⟩,⟨(-10397769799319054592),(-10397762605014637064)⟩⟩,⟨⟨5324639334874958635,5324645526574358958⟩,⟨(-9765521249228226642),(-9765515057528826319)⟩⟩,⟨⟨2630877649629444732,2630882965297213007⟩,⟨(-8675100517773972577),(-8675095202106204302)⟩⟩,⟨⟨645591337282835257,645595891414861592⟩,⟨(-7343217547157573016),(-7343212993025546680)⟩⟩,⟨⟨(-722311349047947076),(-722307456716521378)⟩,⟨(-5937001592477745507),(-5936997700146319809)⟩⟩,⟨⟨(-1577110998638678665),(-1577107679251241999)⟩,⟨(-4577507077911692768),(-4577503758524256102)⟩⟩]
noncomputable def trans92_r5_5 : Fin 16 → CBox := ![⟨⟨(-2025607967018390828),(-2025605143340700372)⟩,⟨(-3345207579745511165),(-3345204756067820709)⟩⟩,⟨⟨(-2169242812620482195),(-2169240415628928818)⟩,⟨(-2286612741450855887),(-2286610344459302510)⟩⟩,⟨⟨(-2098791113949881613),(-2098789083650495078)⟩,⟨(-1421279402705865313),(-1421277372406478778)⟩⟩,⟨⟨(-1891298711516551565),(-1891296995585073963)⟩,⟨(-748642991589615026),(-748641275658137423)⟩⟩,⟨⟨(-1608855719586469193),(-1608854273010657584)⟩,⟨(-254253159587586894),(-254251713011775285)⟩⟩,⟨⟨(-1298784499528209876),(-1298783282593004977)⟩,⟨84853349207173889,84854566142378788⟩⟩,⟨⟨(-994829571426291948),(-994828550231516654)⟩,⟨295778374085468240,295779395280243534⟩⟩,⟨⟨(-718976762303837574),(-718975907227182962)⟩,⟨406414376267888902,406415231344543515⟩⟩,⟨⟨(-483585374409168799),(-483584660260962726)⟩,⟨443068454519836032,443069168668042105⟩⟩,⟨⟨(-293582321797802161),(-293581726235326240)⟩,⟨428947354938442519,428947950500918439⟩⟩,⟨⟨(-148533817970990929),(-148533322475434965)⟩,⟨383359417410313853,383359912905869817⟩⟩,⟨⟨(-44472777645624823),(-44472366286981334)⟩,⟨321476343261399771,321476754620043260⟩⟩,⟨⟨24585261520521704,24585602156211523⟩,⟨254500432915388355,254500773551078174⟩⟩,⟨⟨65460385611502866,65460667104670702⟩,⟨190097052684749745,190097334177917581⟩⟩,⟨⟨84949885694258131,84950117729816601⟩,⟨132973340954333446,132973572989891917⟩⟩,⟨⟨89259475847427092,89259666748189646⟩,⟨85508827965290937,85509018866053491⟩⟩]
noncomputable def trans92_r5_6 : Fin 16 → CBox := ![⟨⟨83677136072757775,83677292731044062⟩,⟨48368730446708752,48368887104995039⟩⟩,⟨⟨72437167926418622,72437296228750196⟩,⟨21053964427604315,21054092729935889⟩⟩,⟨⟨58722720793787216,58722825614189261⟩,⟨2361960077515553,2362064897917598⟩⟩,⟨⟨44759923472684513,44760008934220049⟩,⟨(-9251602415337472),(-9251516953801935)⟩⟩,⟨⟨31964155674844502,31964225175102225⟩,⟨(-15408166744763621),(-15408097244505898)⟩⟩,⟨⟨21107491893118436,21107548302590672⟩,⟨(-17628916249907740),(-17628859840435504)⟩⟩,⟨⟨12484853825112331,12484899495904044⟩,⟨(-17230289781953030),(-17230244111161317)⟩⟩,⟨⟨6064147873957579,6064184777005485⟩,⟨(-15276335301200110),(-15276298398152203)⟩⟩,⟨⟨1612182599150218,1612212381694001⟩,⟨(-12572148185760659),(-12572118403216876)⟩⟩,⟨⟨(-1206749743958814),(-1206725741600146)⟩,⟨(-9684298348559853),(-9684274346201185)⟩⟩,⟨⟨(-2759088395552222),(-2759069098926338)⟩,⟨(-6976558879892816),(-6976539583266932)⟩⟩,⟨⟨(-3394125449825261),(-3394109965904751)⟩,⟨(-4651933812646680),(-4651918328726170)⟩⟩,⟨⟨(-3415881801392821),(-3415869407935288)⟩,⟨(-2794595527929184),(-2794583134471651)⟩⟩,⟨⟨(-3070167177003383),(-3070157274755010)⟩,⟨(-1407656510082752),(-1407646607834379)⟩⟩,⟨⟨(-2542428243488728),(-2542420350627896)⟩,⟨(-444592533200196),(-444584640339364)⟩⟩,⟨⟨(-1962534321096371),(-1962528040841679)⟩,⟨166434115901673,166440396156364⟩⟩]
noncomputable def trans92_r5_7 : Fin 16 → CBox := ![⟨⟨(-1413382027288223),(-1413377042588310)⟩,⟨505113182532020,505118167231933⟩⟩,⟨⟨(-940979286537665),(-940975336323281)⟩,⟨647543148744106,647547098958490⟩⟩,⟨⟨(-564399378695423),(-564396255009609)⟩,⟨659665435411372,659668559097187⟩⟩,⟨⟨(-284620344918872),(-284617879038660)⟩,⟨594365389776117,594367855656329⟩⟩,⟨⟨(-91757934154027),(-91755992172076)⟩,⟨491110949531705,491112891513656⟩⟩,⟨⟨29441273855588,29442800877965⟩,⟨377168597841238,377170124863615⟩⟩,⟨⟨95743764457464,95744962454007⟩,⟨269642099984193,269643297980736⟩⟩,⟨⟨122972419740001,122973358113240⟩,⟨177786683963722,177787622336961⟩⟩,⟨⟨124654486399551,124655220257817⟩,⟨105237234062709,105237967920975⟩⟩,⟨⟨111476265832949,111476839105588⟩,⟨51941696880323,51942270152961⟩⟩,⟨⟨91277205732995,91277652576869⟩,⟨15706498181766,15706945025640⟩⟩,⟨⟨69363937857441,69364285650553⟩,⟨(-6659024784950),(-6658676991838)⟩⟩,⟨⟨48977946072722,48978216162552⟩,⟨(-18562381458923),(-18562111369094)⟩⟩,⟨⟨31800959587988,31801169085529⟩,⟨(-23149315588168),(-23149106090626)⟩⟩,⟨⟨18425303420555,18425465580669⟩,⟨(-23055874791266),(-23055712631152)⟩⟩,⟨⟨8750316253713,8750441609317⟩,⟨(-20323247610117),(-20323122254514)⟩⟩]
noncomputable def trans92_r5_8 : Fin 16 → CBox := ![⟨⟨2290448937262,2290545636709⟩,⟨(-16416965152515),(-16416868453067)⟩⟩,⟨⟨(-1603241926368),(-1603167371378)⟩,⟨(-12304364414964),(-12304289859974)⟩⟩,⟨⟨(-3597219069625),(-3597161702044)⟩,⟨(-8556741939757),(-8556684572176)⟩⟩,⟨⟨(-4290067962294),(-4290023869956)⟩,⟨(-5453853459459),(-5453809367121)⟩⟩,⟨⟨(-4171773561640),(-4171739741199)⟩,⟨(-3077561399589),(-3077527579148)⟩⟩,⟨⟨(-3613330689120),(-3613304771594)⟩,⟨(-1388294337078),(-1388268419553)⟩⟩,⟨⟨(-2874880673250),(-2874860843759)⟩,⟨(-282699251341),(-282679421850)⟩⟩,⟨⟨(-2123424131235),(-2123408972620)⟩,⟨366218295179,366233453795⟩⟩,⟨⟨(-1453863840558),(-1453852275250)⟩,⟨683649606279,683661171587⟩⟩,⟨⟨(-909426310694),(-909417493004)⟩,⟨778880534382,778889352072⟩⟩,⟨⟨(-499293686199),(-499286973567)⟩,⟨739272941095,739279653727⟩⟩,⟨⟨(-212553697442),(-212548591183)⟩,⟨629516419535,629521525794⟩⟩,⟨⟨(-28406937046),(-28403059594)⟩,⟨493928723616,493932601068⟩⟩,⟨⟨76951050206,76953993320⟩,⟨360186708016,360189651130⟩⟩,⟨⟨126136345437,126138575887⟩,⟨243406476072,243408706522⟩⟩,⟨⟨138389408006,138391097519⟩,⟨149924891606,149926581120⟩⟩]
noncomputable def trans92_r5_9 : Fin 16 → CBox := ![⟨⟨128769048569,128770326198⟩,⟨80456948015,80458225643⟩⟩,⟨⟨108211152859,108212118806⟩,⟨32523561435,32524527382⟩⟩,⟨⟨84059568839,84060298141⟩,⟨2180183144,2180912446⟩⟩,⟨⟨60793661236,60794211687⟩,⟨(-14851532926),(-14850982475)⟩⟩,⟨⟨40775980613,40776395469⟩,⟨(-22519388213),(-22518973358)⟩⟩,⟨⟨24920020354,24920333000⟩,⟨(-24114816166),(-24114503520)⟩⟩,⟨⟨13232698316,13232933652⟩,⟨(-22173066855),(-22172831520)⟩⟩,⟨⟨5221936565,5222113691⟩,⟨(-18509775351),(-18509598226)⟩⟩,⟨⟨180591880,180725016⟩,⟨(-14327938490),(-14327805354)⟩⟩,⟨⟨(-2631936945),(-2631836849)⟩,⟨(-10350477960),(-10350377864)⟩⟩,⟨⟨(-3886199542),(-3886124361)⟩,⟨(-6950697872),(-6950622690)⟩⟩,⟨⟨(-4134467576),(-4134411101)⟩,⟨(-4265750568),(-4265694093)⟩⟩,⟨⟨(-3798560257),(-3798517878)⟩,⟨(-2287057010),(-2287014631)⟩⟩,⟨⟨(-3178823285),(-3178791469)⟩,⟨(-927198993),(-927167177)⟩⟩,⟨⟨(-2473558369),(-2473534502)⟩,⟨(-65892773),(-65868906)⟩⟩,⟨⟨(-1801804178),(-1801786177)⟩,⟨420983262,421001264⟩⟩]
noncomputable def trans92_r5_10 : Fin 16 → CBox := ![⟨⟨(-1225199624),(-1225186052)⟩,⟨645084414,645097986⟩⟩,⟨⟨(-766722977),(-766712735)⟩,⟨698177778,698188021⟩⟩,⟨⟨(-425486803),(-425479080)⟩,⟨650441782,650449505⟩⟩,⟨⟨(-187621977),(-187616147)⟩,⟨552079706,552085536⟩⟩,⟨⟨(-33740180),(-33735784)⟩,⟨436542916,436547313⟩⟩,⟨⟨56348127,56351446⟩,⟨324246648,324249968⟩⟩,⟨⟨100964728,100967234⟩,⟨226114527,226117033⟩⟩,⟨⟨115322148,115324042⟩,⟨146612853,146614746⟩⟩,⟨⟨111203427,111204857⟩,⟨86152092,86153521⟩⟩,⟨⟨97179964,97181046⟩,⟨42864271,42865353⟩⟩,⟨⟨79096605,79097424⟩,⟨13834760,13835579⟩⟩,⟨⟨60646022,60646644⟩,⟨(-4104965),(-4104344)⟩⟩,⟨⟨43925681,43926153⟩,⟨(-13914498),(-13914026)⟩⟩,⟨⟨29921681,29922039⟩,⟨(-18114130),(-18113772)⟩⟩,⟨⟨18897806,18898078⟩,⟨(-18707286),(-18707013)⟩⟩,⟨⟨10688986,10689196⟩,⟨(-17194965),(-17194756)⟩⟩]
noncomputable def trans92_r5_11 : Fin 16 → CBox := ![⟨⟨4909692,4909852⟩,⟨(-14638764),(-14638605)⟩⟩,⟨⟨1092662,1092785⟩,⟨(-11743391),(-11743268)⟩⟩,⟨⟨(-1225786),(-1225691)⟩,⟨(-8940682),(-8940587)⟩⟩,⟨⟨(-2459039),(-2458966)⟩,⟨(-6465220),(-6465147)⟩⟩,⟨⟨(-2949700),(-2949644)⟩,⟨(-4417099),(-4417042)⟩⟩,⟨⟨(-2965708),(-2965663)⟩,⟨(-2810841),(-2810796)⟩⟩,⟨⟨(-2705963),(-2705928)⟩,⟨(-1611463),(-1611429)⟩⟩,⟨⟨(-2310610),(-2310582)⟩,⟨(-759644),(-759617)⟩⟩,⟨⟨(-1872773),(-1872751)⟩,⟨(-188217),(-188195)⟩⟩,⟨⟨(-1449875),(-1449857)⟩,⟨167828,167846⟩⟩,⟨⟨(-1073549),(-1073534)⟩,⟨365979,365994⟩⟩,⟨⟨(-757754),(-757741)⟩,⟨453937,453951⟩⟩,⟨⟨(-505063),(-505053)⟩,⟨469319,469330⟩⟩,⟨⟨(-311312),(-311303)⟩,⟨440460,440469⟩⟩,⟨⟨(-168865),(-168857)⟩,⟨387770,387778⟩⟩,⟨⟨(-68791),(-68784)⟩,⟨325245,325252⟩⟩]
noncomputable def trans92_r5_12 : Fin 16 → CBox := ![⟨⟨(-2218),(-2212)⟩,⟨261932,261938⟩⟩,⟨⟨38904,38909⟩,⟨203217,203223⟩⟩,⟨⟨61443,61448⟩,⟨151896,151901⟩⟩,⟨⟨70990,70995⟩,⟨109017,109022⟩⟩,⟨⟨71914,71919⟩,⟨74524,74529⟩⟩,⟨⟨67504,67509⟩,⟨47717,47722⟩⟩,⟨⟨60145,60149⟩,⟨27580,27585⟩⟩,⟨⟨51496,51500⟩,⟨12992,12996⟩⟩,⟨⟨42654,42658⟩,⟨2857,2861⟩⟩,⟨⟨34299,34303⟩,⟨(-3815),(-3811)⟩⟩,⟨⟨26808,26813⟩,⟨(-7877),(-7872)⟩⟩,⟨⟨20351,20355⟩,⟨(-10035),(-10031)⟩⟩,⟨⟨14960,14964⟩,⟨(-10856),(-10852)⟩⟩,⟨⟨10580,10584⟩,⟨(-10777),(-10773)⟩⟩,⟨⟨7112,7116⟩,⟨(-10132),(-10128)⟩⟩,⟨⟨4434,4438⟩,⟨(-9162),(-9158)⟩⟩]
noncomputable def trans92_r5_13 : Fin 16 → CBox := ![⟨⟨2419,2422⟩,⟨(-8041),(-8037)⟩⟩,⟨⟨946,950⟩,⟨(-6885),(-6881)⟩⟩,⟨⟨(-93),(-89)⟩,⟨(-5770),(-5766)⟩⟩,⟨⟨(-795),(-791)⟩,⟨(-4742),(-4739)⟩⟩,⟨⟨(-1237),(-1234)⟩,⟨(-3825),(-3821)⟩⟩,⟨⟨(-1488),(-1484)⟩,⟨(-3027),(-3023)⟩⟩,⟨⟨(-1598),(-1594)⟩,⟨(-2347),(-2343)⟩⟩,⟨⟨(-1610),(-1606)⟩,⟨(-1779),(-1775)⟩⟩,⟨⟨(-1555),(-1551)⟩,⟨(-1311),(-1307)⟩⟩,⟨⟨(-1458),(-1455)⟩,⟨(-932),(-928)⟩⟩,⟨⟨(-1337),(-1334)⟩,⟨(-630),(-626)⟩⟩,⟨⟨(-1205),(-1201)⟩,⟨(-392),(-389)⟩⟩,⟨⟨(-1070),(-1066)⟩,⟨(-209),(-205)⟩⟩,⟨⟨(-939),(-935)⟩,⟨(-69),(-66)⟩⟩,⟨⟨(-815),(-812)⟩,⟨35,38⟩⟩,⟨⟨(-701),(-698)⟩,⟨109,113⟩⟩]
noncomputable def trans92_r5_14 : Fin 16 → CBox := ![⟨⟨(-598),(-595)⟩,⟨162,165⟩⟩,⟨⟨(-506),(-503)⟩,⟨197,200⟩⟩,⟨⟨(-426),(-422)⟩,⟨218,221⟩⟩,⟨⟨(-356),(-352)⟩,⟨228,232⟩⟩,⟨⟨(-294),(-291)⟩,⟨232,235⟩⟩,⟨⟨(-242),(-238)⟩,⟨230,233⟩⟩,⟨⟨(-197),(-194)⟩,⟨224,227⟩⟩,⟨⟨(-159),(-156)⟩,⟨216,219⟩⟩,⟨⟨(-126),(-123)⟩,⟨205,208⟩⟩,⟨⟨(-99),(-96)⟩,⟨194,197⟩⟩,⟨⟨(-76),(-73)⟩,⟨183,186⟩⟩,⟨⟨(-57),(-54)⟩,⟨171,174⟩⟩,⟨⟨(-42),(-38)⟩,⟨160,163⟩⟩,⟨⟨(-28),(-25)⟩,⟨149,153⟩⟩,⟨⟨(-17),(-14)⟩,⟨139,142⟩⟩,⟨⟨(-9),(-6)⟩,⟨130,133⟩⟩]
noncomputable def trans92_r5_15 : Fin 16 → CBox := ![⟨⟨(-1),2⟩,⟨121,124⟩⟩,⟨⟨5,8⟩,⟨113,116⟩⟩,⟨⟨10,13⟩,⟨106,109⟩⟩,⟨⟨14,17⟩,⟨99,103⟩⟩,⟨⟨17,20⟩,⟨93,97⟩⟩,⟨⟨19,22⟩,⟨88,91⟩⟩,⟨⟨22,25⟩,⟨84,87⟩⟩,⟨⟨23,27⟩,⟨79,83⟩⟩,⟨⟨25,28⟩,⟨76,79⟩⟩,⟨⟨26,29⟩,⟨73,76⟩⟩,⟨⟨27,30⟩,⟨71,74⟩⟩,⟨⟨27,31⟩,⟨68,72⟩⟩,⟨⟨27,31⟩,⟨66,70⟩⟩,⟨⟨28,31⟩,⟨66,69⟩⟩,⟨⟨28,31⟩,⟨65,68⟩⟩,⟨⟨28,32⟩,⟨64,68⟩⟩]
noncomputable def trans92_r5 : Fin 16 → Fin 16 → CBox := ![trans92_r5_0,trans92_r5_1,trans92_r5_2,trans92_r5_3,trans92_r5_4,trans92_r5_5,trans92_r5_6,trans92_r5_7,trans92_r5_8,trans92_r5_9,trans92_r5_10,trans92_r5_11,trans92_r5_12,trans92_r5_13,trans92_r5_14,trans92_r5_15]
noncomputable def trans92 : Fin 6 → Fin 16 → Fin 16 → CBox := ![trans92_r0,trans92_r1,trans92_r2,trans92_r3,trans92_r4,trans92_r5]
noncomputable def trans93Expr (j : Fin 6) (i k : Fin 16) : CBox := (trans92 j i k).mul (transStep j i k)
noncomputable def trans94_r0_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r0 : Fin 16 → Fin 16 → CBox := ![trans94_r0_0,trans94_r0_1,trans94_r0_2,trans94_r0_3,trans94_r0_4,trans94_r0_5,trans94_r0_6,trans94_r0_7,trans94_r0_8,trans94_r0_9,trans94_r0_10,trans94_r0_11,trans94_r0_12,trans94_r0_13,trans94_r0_14,trans94_r0_15]
noncomputable def trans94_r1_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r1 : Fin 16 → Fin 16 → CBox := ![trans94_r1_0,trans94_r1_1,trans94_r1_2,trans94_r1_3,trans94_r1_4,trans94_r1_5,trans94_r1_6,trans94_r1_7,trans94_r1_8,trans94_r1_9,trans94_r1_10,trans94_r1_11,trans94_r1_12,trans94_r1_13,trans94_r1_14,trans94_r1_15]
noncomputable def trans94_r2_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r2 : Fin 16 → Fin 16 → CBox := ![trans94_r2_0,trans94_r2_1,trans94_r2_2,trans94_r2_3,trans94_r2_4,trans94_r2_5,trans94_r2_6,trans94_r2_7,trans94_r2_8,trans94_r2_9,trans94_r2_10,trans94_r2_11,trans94_r2_12,trans94_r2_13,trans94_r2_14,trans94_r2_15]
noncomputable def trans94_r3_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r3 : Fin 16 → Fin 16 → CBox := ![trans94_r3_0,trans94_r3_1,trans94_r3_2,trans94_r3_3,trans94_r3_4,trans94_r3_5,trans94_r3_6,trans94_r3_7,trans94_r3_8,trans94_r3_9,trans94_r3_10,trans94_r3_11,trans94_r3_12,trans94_r3_13,trans94_r3_14,trans94_r3_15]
noncomputable def trans94_r4_0 : Fin 16 → CBox := ![⟨⟨11,15⟩,⟨(-13),(-10)⟩⟩,⟨⟨11,15⟩,⟨(-13),(-10)⟩⟩,⟨⟨11,14⟩,⟨(-13),(-10)⟩⟩,⟨⟨11,14⟩,⟨(-13),(-10)⟩⟩,⟨⟨10,14⟩,⟨(-14),(-10)⟩⟩,⟨⟨10,13⟩,⟨(-14),(-11)⟩⟩,⟨⟨10,13⟩,⟨(-13),(-10)⟩⟩,⟨⟨9,12⟩,⟨(-13),(-10)⟩⟩,⟨⟨8,11⟩,⟨(-13),(-10)⟩⟩,⟨⟨7,11⟩,⟨(-13),(-10)⟩⟩,⟨⟨6,10⟩,⟨(-13),(-9)⟩⟩,⟨⟨6,9⟩,⟨(-13),(-9)⟩⟩,⟨⟨5,8⟩,⟨(-12),(-9)⟩⟩,⟨⟨4,7⟩,⟨(-12),(-9)⟩⟩,⟨⟨3,6⟩,⟨(-11),(-8)⟩⟩,⟨⟨3,6⟩,⟨(-11),(-8)⟩⟩]
noncomputable def trans94_r4_1 : Fin 16 → CBox := ![⟨⟨2,5⟩,⟨(-10),(-7)⟩⟩,⟨⟨1,4⟩,⟨(-10),(-7)⟩⟩,⟨⟨0,3⟩,⟨(-10),(-7)⟩⟩,⟨⟨(-1),2⟩,⟨(-9),(-6)⟩⟩,⟨⟨(-1),2⟩,⟨(-9),(-6)⟩⟩,⟨⟨(-2),2⟩,⟨(-8),(-5)⟩⟩,⟨⟨(-2),1⟩,⟨(-7),(-4)⟩⟩,⟨⟨(-2),1⟩,⟨(-7),(-4)⟩⟩,⟨⟨(-3),1⟩,⟨(-6),(-2)⟩⟩,⟨⟨(-3),0⟩,⟨(-5),(-2)⟩⟩,⟨⟨(-3),0⟩,⟨(-5),(-2)⟩⟩,⟨⟨(-3),0⟩,⟨(-4),(-1)⟩⟩,⟨⟨(-3),0⟩,⟨(-4),(-1)⟩⟩,⟨⟨(-3),0⟩,⟨(-4),(-1)⟩⟩,⟨⟨(-3),0⟩,⟨(-3),0⟩⟩,⟨⟨(-3),0⟩,⟨(-3),1⟩⟩]
noncomputable def trans94_r4_2 : Fin 16 → CBox := ![⟨⟨(-3),0⟩,⟨(-2),1⟩⟩,⟨⟨(-3),0⟩,⟨(-2),1⟩⟩,⟨⟨(-3),0⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),0⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_3 : Fin 16 → CBox := ![⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),1⟩,⟨(-2),1⟩⟩,⟨⟨(-1),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩]
noncomputable def trans94_r4_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans94_r4 : Fin 16 → Fin 16 → CBox := ![trans94_r4_0,trans94_r4_1,trans94_r4_2,trans94_r4_3,trans94_r4_4,trans94_r4_5,trans94_r4_6,trans94_r4_7,trans94_r4_8,trans94_r4_9,trans94_r4_10,trans94_r4_11,trans94_r4_12,trans94_r4_13,trans94_r4_14,trans94_r4_15]
noncomputable def trans94_r5_0 : Fin 16 → CBox := ![⟨⟨21363397095427164232157,21363398956005478470537⟩,⟨(-3115804863959376521368),(-3115803003381062282984)⟩⟩,⟨⟨21291043237110784430550,21291045094227756782432⟩,⟨(-3172355433153027651806),(-3172353576036055299920)⟩⟩,⟨⟨21146457347445520288880,21146459197655281841730⟩,⟨(-3284285118249202093572),(-3284283268039440540718)⟩⟩,⟨⟨20929899299471376580930,20929901139365301913590⟩,⟨(-3449270432040987118945),(-3449268592147061786282)⟩⟩,⟨⟨20641798688215675428130,20641800514440535259702⟩,⟨(-3663874631323081633844),(-3663872805098221802267)⟩⟩,⟨⟨20282800461416900362583,20282802270692672172873⟩,⟨(-3923605712202943538880),(-3923603902927171728587)⟩⟩,⟨⟨19853822308497096816089,19853824097633959837980⟩,⟨(-4222993363738568642170),(-4222991574601705620275)⟩⟩,⟨⟨19356120984026690329849,19356122749941571713089⟩,⟨(-4555684450066152727611),(-4555682684151271344368)⟩⟩,⟨⟨18791364203845493502194,18791365943577154603013⟩,⟨(-4914556356304174669333),(-4914554616572513568509)⟩⟩,⟨⟨18161704323859642606788,18161706034583645944615⟩,⟨(-5291847228400235490286),(-5291845517676232152454)⟩⟩,⟨⟨17469849712693165258929,17469851391735000857856⟩,⟨(-5679301761491612292201),(-5679300082449776693269)⟩⟩,⟨⟨16719129576923317187949,16719131221911850584704⟩,⟨(-6068330751579517338577),(-6068329106590983941816)⟩⟩,⟨⟨15913548006251317475292,15913549614851245627470⟩,⟨(-6450182133641043946905),(-6450180525041115794721)⟩⟩,⟨⟨15057823183746567403175,15057824753804257305742⟩,⟨(-6816120706963518631507),(-6816119136905828728935)⟩⟩,⟨⟨14157408062150324351097,14157409591698517534774⟩,⟨(-7157613216666079399008),(-7157611687117886215325)⟩⟩,⟨⟨13218489335147413813141,13218490822415327221080⟩,⟨(-7466514953864968897273),(-7466513466597055489329)⟩⟩]
noncomputable def trans94_r5_1 : Fin 16 → CBox := ![⟨⟨12247962228334748330228,12247963671748112108066⟩,⟨(-7735253585150766631388),(-7735252141737402853545)⟩⟩,⟨⟨11253379480574791141401,11253380878765524956548⟩,⟨(-7957005561953615431769),(-7957004163762881616616)⟩⟩,⟨⟨10242873859414619860499,10242875211215242255123⟩,⟨(-8125860225872439300111),(-8125858874071816905483)⟩⟩,⟨⟨9225054622297450433232,9225055926749562103707⟩,⟨(-8236966649274035794650),(-8236965344821924124170)⟩⟩,⟨⟨8208879459389552806110,8208880715733328045288⟩,⟨(-8286658358156791272321),(-8286657101813016033139)⟩⟩,⟨⟨7203504588166811050385,7203505795850292107299⟩,⟨(-8272551396326538755845),(-8272550188643057698927)⟩⟩,⟨⟨6218116764344911051810,6218117923006326410620⟩,⟨(-8193611716436864869239),(-8193610557775449510425)⟩⟩,⟨⟨5261751974933192798076,5261753084414395770407⟩,⟨(-8050188624083683771852),(-8050187514602480799518)⟩⟩,⟨⟨4343106434395278241728,4343107494714967784941⟩,⟨(-7844011942729686600018),(-7844010882409997056802)⟩⟩,⟨⟨3470346163316773588143,3470347174678378990274⟩,⟨(-7578151684780109148860),(-7578150673418503746727)⟩⟩,⟨⟨2650921846711754921087,2650922809478853073192⟩,⟨(-7256940269256910378949),(-7256939306489812226844)⟩⟩,⟨⟨1891395810094730288021,1891396724801771140640⟩,⟨(-6885858670658895650972),(-6885857755951854798352)⟩⟩,⟨⟨1197287792559132879775,1197288659879655294316⟩,⟨(-6471389257717091807455),(-6471388390396569392914)⟩⟩,⟨⟨572945727197671631305,572946547985671654702⟩,⟨(-6020839420367184568103),(-6020838599579184544706)⟩⟩,⟨⟨21446967286924882749,21447742544859361946⟩,⟨(-5542141319384785983185),(-5542140544126851503989)⟩⟩,⟨⟨(-455465656097079522575),(-455464925302859397702)⟩,⟨(-5043634159055523356989),(-5043633428261303232117)⟩⟩]
noncomputable def trans94_r5_2 : Fin 16 → CBox := ![⟨⟨(-857409852752314161760),(-857409165264655952267)⟩,⟨(-4533836215672003023466),(-4533835528184344813974)⟩⟩,⟨⟨(-1185350355241847280111),(-1185349709792199039342)⟩,⟨(-4021214400045590006645),(-4021213754595941765876)⟩⟩,⟨⟨(-1441545848749239492974),(-1441545244002470816261)⟩,⟨(-3513959350611059605251),(-3513958745864290928539)⟩⟩,⟨⟨(-1629457972171273479349),(-1629457406708688827397)⟩,⟨(-3019773920295813193342),(-3019773354833228541392)⟩⟩,⟨⟨(-1753625609947343184392),(-1753625082304455854443)⟩,⟨(-2545682429316427527507),(-2545681901673540197560)⟩⟩,⟨⟨(-1819509165332119894801),(-1819508673956410643386)⟩,⟨(-2097867222522218885179),(-2097866731146509633765)⟩⟩,⟨⟨(-1833310772007313471630),(-1833310315359186348170)⟩,⟨(-1681537927117995822598),(-1681537470469868699140)⟩⟩,⟨⟨(-1801777393939284436753),(-1801776970438392999072)⟩,⟨(-1300837408811909526179),(-1300836985311018088499)⟩⟩,⟨⟨(-1731994426206286624679),(-1731994034275602099604)⟩,⟨(-958786838865686934100),(-958786446935002409025)⟩⟩,⟨⟨(-1631177706864125403060),(-1631177344890920431458)⟩,⟨(-657270594245595254412),(-657270232272390282811)⟩⟩,⟨⟨(-1506471763367219017013),(-1506471429772590764993)⟩,⟨(-397060004549238465218),(-397059670954610213198)⟩⟩,⟨⟨(-1364761653997076664067),(-1364761347199606177537)⟩,⟨(-177873324548075771581),(-177873017750605285052)⟩⟩,⟨⟨(-1212504951420725153114),(-1212504669872952496913)⟩,⟨1532165160758649379,1532446708531305580⟩⟩,⟨⟨(-1055589301813558928290),(-1055589043981466594470)⟩,⟨143241266265720559268,143241524097812893088⟩⟩,⟨⟨(-899219643421619977337),(-899219407820067950898)⟩,⟨250041457716403788168,250041693317955814608⟩⟩,⟨⟨(-747837663220855560893),(-747837448391093265255)⟩,⟨325269853533193180657,325270068362955476296⟩⟩]
noncomputable def trans94_r5_3 : Fin 16 → CBox := ![⟨⟨(-605074495548776750514),(-605074300092223009369)⟩,⟨372653632014609465773,372653827471163206919⟩⟩,⟨⟨(-473736112436762939089),(-473735934986112513065)⟩,⟨396150910872326668920,396151088322977094944⟩⟩,⟨⟨(-355819406530710397248),(-355819245785887277491)⟩,⟨399798564774719206139,399798725519542325897⟩⟩,⟨⟨(-252555701274096557174),(-252555555977165629603)⟩,⟨387572700648275964427,387572845945206891999⟩⟩,⟨⟨(-164477400768071638519),(-164477269731439990050)⟩,⟨363266481646608444157,363266612683240092626⟩⟩,⟨⟨(-91502758966880005034),(-91502641047190967268)⟩,⟨330388793204185306941,330388911123874344707⟩⟩,⟨⟨(-33033328206263359324),(-33033222332052549740)⟩,⟨292085953419008441393,292086059293219250977⟩⟩,⟨⟨11941454942918979183,11941549793650492935⟩,⟨251087364354217070592,251087459204948584344⟩⟩,⟨⟨44737890116313719558,44737974894570940253⟩,⟨209674757795426382380,209674842573683603076⟩⟩,⟨⟨66874718230821754816,66874793840112868157⟩,⟨169673575145007775068,169673650754298888409⟩⟩,⟨⟨79977106926438961906,79977174221510396875⟩,⟨132464091739524869485,132464159034596304455⟩⟩,⟨⟨85691270511253332809,85691330408987427979⟩,⟨99009188914464714766,99009248812198809935⟩⟩,⟨⟨85612143401087808132,85612196590069670002⟩,⟨69895214871507924457,69895268060489786327⟩⟩,⟨⟨81225560332872269614,81225607461047421256⟩,⟨45382159490464717688,45382206618639869329⟩⟩,⟨⟨73865465313020736264,73865506973054247297⟩,⟨25459389917487721994,25459431577521233027⟩⟩,⟨⟨64685822177432258427,64685858922124963198⟩,⟨9903421008218072906,9903457752910777676⟩⟩]
noncomputable def trans94_r5_4 : Fin 16 → CBox := ![⟨⟨54646179399941427685,54646211731723075967⟩,⟨(-1665405733934274428),(-1665373402152626145)⟩⟩,⟨⟨44509276900468629075,44509305286582257052⟩,⟨(-9729936860228154799),(-9729908474114526821)⟩⟩,⟨⟨34848689630465128522,34848714492823898071⟩,⟨(-14828915763673832142),(-14828890901315062593)⟩⟩,⟨⟨26064283261688583562,26064304989036384702⟩,⟨(-17516755102256937639),(-17516733374909136499)⟩⟩,⟨⟨18403201899106086167,18403220840559632050⟩,⟨(-18331125750418423766),(-18331106808964877882)⟩⟩,⟨⟨11984196265452452529,11984212741604784901⟩,⟨(-17768550301746259824),(-17768533825593927452)⟩⟩,⟨⟨6823306640929762614,6823320937875583722⟩,⟨(-16267704373565355671),(-16267690076619534563)⟩⟩,⟨⟨2859206426301398385,2859218804466208700⟩,⟨(-14199743673363548358),(-14199731295198738043)⟩⟩,⟨⟨(-23142872509990405),(-23132181959919959)⟩,⟨(-11864698100985297095),(-11864687410435226650)⟩⟩,⟨⟨(-1971507879648414197),(-1971498667086275964)⟩,⟨(-9492806687443783281),(-9492797474881645049)⟩⟩,⟨⟨(-3148693103705396326),(-3148685184047910791)⟩,⟨(-7249601290877719589),(-7249593371220234054)⟩⟩,⟨⟨(-3718435651218487488),(-3718428858198557983)⟩,⟨(-5243569443614908448),(-5243562650594978943)⟩⟩,⟨⟨(-3834891881851383577),(-3834886069864074614)⟩,⟨(-3535319885995743984),(-3535314074008435021)⟩⟩,⟨⟨(-3635495860802694000),(-3635490898713125838)⟩,⟨(-2147318693655162053),(-2147313731565593891)⟩⟩,⟨⟨(-3236804204953397260),(-3236799978858055313)⟩,⟨(-1073439545164022084),(-1073435319068680136)⟩⟩,⟨⟨(-2732837923132554652),(-2732834331960160996)⟩,⟨(-287760243134658414),(-287756651962264757)⟩⟩]
noncomputable def trans94_r5_5 : Fin 16 → CBox := ![⟨⟨(-2195383856800944210),(-2195380812969548491)⟩,⟨247776958513143946,247780002344539666⟩⟩,⟨⟨(-1675718132887989074),(-1675715558479440049)⟩,⟨577053823501371809,577056397909920834⟩⟩,⟨⟨(-1207251291641570833),(-1207249119166085819)⟩,⟨744880732796285575,744882905271770589⟩⟩,⟨⟨(-808658539549055293),(-808656710367013224)⟩,⟨793469159141101169,793470988323143238⟩⟩,⟨⟨(-487138131537874198),(-487136595369780080)⟩,⟨760139720511083691,760141256679177808⟩⟩,⟨⟨(-241526657277018091),(-241525369964660727)⟩,⟨676079942692322456,676081230004679820⟩⟩,⟨⟨(-65084006854290834),(-65082930829141432)⟩,⟨565939602038652384,565940678063801785⟩⟩,⟨⟨52162946824183063,52163844241996674⟩,⟨448047925321028338,448048822738841949⟩⟩,⟨⟨121564399355942290,121565145860158385⟩,⟨335050675045653109,335051421549869204⟩⟩,⟨⟨154475135563870873,154475755581505954⟩,⟨234790739676819047,234791359694454128⟩⟩,⟨⟨161324819279373869,161325333000999157⟩,⟨151288210758186699,151288724479811987⟩⟩,⟨⟨151067323434797368,151067748150874429⟩,⟨85710645405736284,85711070121813345⟩⟩,⟨⟨130934043288866237,130934393505598506⟩,⟨37257852673433096,37258202890165366⟩⟩,⟨⟨106414201516988853,106414489695778752⟩,⟨3915600301320102,3915888480110001⟩⟩,⟨⟨81390171756359153,81390408280200905⟩,⟨(-16942371369211301),(-16942134845369549)⟩⟩,⟨⟨58365399803845394,58365593550030242⟩,⟨(-28105404764310247),(-28105211018125400)⟩⟩]
noncomputable def trans94_r5_6 : Fin 16 → CBox := ![⟨⟨38734469276888973,38734627570342853⟩,⟨(-32217913863415500),(-32217755569961620)⟩⟩,⟨⟨23057483962239200,23057613026881223⟩,⟨(-31591878367564236),(-31591749302922214)⟩⟩,⟨⟨11312925335602962,11313030304554268⟩,⟨(-28115501823952691),(-28115396855001384)⟩⟩,⟨⟨3113612562240131,3113697755903133⟩,⟨(-23233182411067481),(-23233097217404480)⟩⟩,⟨⟨(-2121124379489218),(-2121055415250931)⟩,⟨(-17973829019160524),(-17973760054922237)⟩⟩,⟨⟨(-5037605887375506),(-5037550172652539)⟩,⟨(-13007916847971650),(-13007861133248683)⟩⟩,⟨⟨(-6260546499715401),(-6260501602801199)⟩,⟨(-8717733496052352),(-8717688599138150)⟩⟩,⟨⟨(-6340119474681380),(-6340083368635046)⟩,⟨(-5269419018496978),(-5269382912450644)⟩⟩,⟨⟨(-5726010584220654),(-5725981584146993)⟩,⟨(-2679226157257565),(-2679197157183904)⟩⟩,⟨⟨(-4761127953549083),(-4761104694558730)⟩,⟨(-869665625409286),(-869642366418933)⟩⟩,⟨⟨(-3688343053275135),(-3688324445343515)⟩,⟨286262566674494,286281174606114⟩⟩,⟨⟨(-2664746832117949),(-2664731974206557)⟩,⟨932726594552301,932741452463693⟩⟩,⟨⟨(-1779167562479524),(-1779155729069722)⟩,⟨1209407966285396,1209419799695199⟩⟩,⟨⟨(-1069934110664967),(-1069924703202697)⟩,⟨1238697833637173,1238707241099444⟩⟩,⟨⟨(-540963597590634),(-540956136965816)⟩,⟨1119688335734280,1119695796359098⟩⟩,⟨⟨(-175144955752079),(-175139049647640)⟩,⟨926973403587269,926979309691708⟩⟩]
noncomputable def trans94_r5_7 : Fin 16 → CBox := ![⟨⟨55340160866319,55344824529909⟩,⟨712523513933870,712528177597460⟩⟩,⟨⟨181659077443260,181662754112981⟩,⟨509237057920698,509240734590419⟩⟩,⟨⟨233556457394493,233559349596935⟩,⟨335129870619186,335132762821628⟩⟩,⟨⟨236661730731803,236664001864784⟩,⟨197458053710851,197460324843833⟩⟩,⟨⟨211341240333717,211343019461350⟩,⟨96351424648065,96353203775698⟩⟩,⟨⟨172602174735850,172603566228643⟩,⟨27754367657031,27755759149824⟩⟩,⟨⟨130634718953081,130635804746812⟩,⟨(-14372471863186),(-14371386069455)⟩⟩,⟨⟨91672825430837,91673671306239⟩,⟨(-36535647979384),(-36534802103982)⟩⟩,⟨⟨58946602475549,58947260383389⟩,⟨(-44768525356213),(-44767867448373)⟩⟩,⟨⟨33580647999985,33581159116030⟩,⟨(-44137101858665),(-44136590742621)⟩⟩,⟨⟨15358008247416,15358404437091⟩,⟨(-38564206901049),(-38563810711374)⟩⟩,⟨⟨3317661933490,3317968582289⟩,⟨(-30860079350507),(-30859772701708)⟩⟩,⟨⟨(-3814170379501),(-3813933577339)⟩,⟨(-22869607766598),(-22869370964436)⟩⟩,⟨⟨(-7339434507965),(-7339251867082)⟩,⟨(-15670103630026),(-15669920989142)⟩⟩,⟨⟨(-8421863252732),(-8421722683733)⟩,⟨(-9775087824075),(-9774947255076)⟩⟩,⟨⟨(-8008336434283),(-8008228390239)⟩,⟨(-5317493849511),(-5317385805468)⟩⟩]
noncomputable def trans94_r5_8 : Fin 16 → CBox := ![⟨⟨(-6809944469197),(-6809861602871)⟩,⟨(-2199310020502),(-2199227154175)⟩⟩,⟨⟨(-5319472008005),(-5319408487548)⟩,⟨(-204164327517),(-204100807060)⟩⟩,⟨⟨(-3847552594239),(-3847504001389)⟩,⟨924727315238,924775908088⟩⟩,⟨⟨(-2565079128194),(-2565041998243)⟩,⟨1435695264168,1435732394119⟩⟩,⟨⟨(-1544022855866),(-1543994543068)⟩,⟨1542147047900,1542175360698⟩⟩,⟨⟨(-792389116007),(-792367547181)⟩,⟨1411968860955,1411990429782⟩⟩,⟨⟨(-281601464289),(-281585059841)⟩,⟨1167160145472,1167176549919⟩⟩,⟨⟨33723535013,33736000654⟩,⟨889259474379,889271940020⟩⟩,⟨⟨202696236613,202705690398⟩,⟨627346038052,627355491837⟩⟩,⟨⟨270427606984,270434771478⟩,⟨406491505247,406498669741⟩⟩,⟨⟨274242061682,274247482876⟩,⟨235415991560,235421412754⟩⟩,⟨⟨242549209876,242553308763⟩,⟨112750761725,112754860612⟩⟩,⟨⟨195329795618,195332889192⟩,⟨31748804715,31751898290⟩⟩,⟨⟨145453439164,145455772959⟩,⟨(-16450903138),(-16448569343)⟩⟩,⟨⟨100290396290,100292154136⟩,⟨(-40765364248),(-40763606402)⟩⟩,⟨⟨63283092265,63284415611⟩,⟨(-49031480314),(-49030156967)⟩⟩]
noncomputable def trans94_r5_9 : Fin 16 → CBox := ![⟨⟨35298257161,35299251725⟩,⟨(-47519006994),(-47518012431)⟩⟩,⟨⟨15688764699,15689511989⟩,⟨(-40860541983),(-40859794693)⟩⟩,⟨⟨3062988104,3063548821⟩,⟨(-32218478863),(-32217918146)⟩⟩,⟨⟨(-4202518882),(-4202098301)⟩,⟨(-23560341471),(-23559920890)⟩⟩,⟨⟨(-7654903039),(-7654588034)⟩,⟨(-15958479581),(-15958164577)⟩⟩,⟨⟨(-8607095940),(-8606860026)⟩,⟨(-9865223936),(-9864988022)⟩⟩,⟨⟨(-8081437801),(-8081261333)⟩,⟨(-5339987990),(-5339811521)⟩⟩,⟨⟨(-6815510964),(-6815378976)⟩,⟨(-2221648647),(-2221516659)⟩⟩,⟨⟨(-5300943511),(-5300844924)⟩,⟨(-249534589),(-249436003)⟩⟩,⟨⟨(-3835164828),(-3835091172)⟩,⟨858644853,858718508⟩⟩,⟨⟨(-2573642007),(-2573587032)⟩,⟨1361960233,1362015208⟩⟩,⟨⟨(-1575804682),(-1575763645)⟩,⟨1474927839,1474968876⟩⟩,⟨⟨(-841794500),(-841763900)⟩,⟨1361534411,1361565012⟩⟩,⟨⟨(-339660428),(-339637599)⟩,⟨1138287141,1138309970⟩⟩,⟨⟨(-24003961),(-23986943)⟩,⟨881741238,881758256⟩⟩,⟨⟨152305554,152318309⟩,⟨637495359,637508114⟩⟩]
noncomputable def trans94_r5_10 : Fin 16 → CBox := ![⟨⟨231602678,231612234⟩,⟨428854925,428864482⟩⟩,⟨⟨248496436,248503602⟩,⟨264239022,264246189⟩⟩,⟨⟨229237565,229242936⟩,⟨142994176,142999546⟩⟩,⟨⟨192396885,192400914⟩,⟨59633660,59637689⟩⟩,⟨⟨150163909,150166929⟩,⟨6709303,6712323⟩⟩,⟨⟨109818786,109821053⟩,⟨(-23403339),(-23401073)⟩⟩,⟨⟨75117201,75118902⟩,⟨(-37521263),(-37519562)⟩⟩,⟨⟨47459793,47461071⟩,⟨(-41220264),(-41218987)⟩⟩,⟨⟨26804069,26805028⟩,⟨(-38748937),(-38747978)⟩⟩,⟨⟨12327953,12328674⟩,⟨(-33139729),(-33139008)⟩⟩,⟨⟨2880249,2880793⟩,⟨(-26412437),(-26411894)⟩⟩,⟨⟨(-2737222),(-2736812)⟩,⟨(-19803024),(-19802614)⟩⟩,⟨⟨(-5611498),(-5611188)⟩,⟨(-13978826),(-13978516)⟩⟩,⟨⟨(-6645709),(-6645475)⟩,⟨(-9220986),(-9220751)⟩⟩,⟨⟨(-6540810),(-6540632)⟩,⟨(-5567802),(-5567624)⟩⟩,⟨⟨(-5808769),(-5808632)⟩,⟨(-2920285),(-2920149)⟩⟩]
noncomputable def trans94_r5_11 : Fin 16 → CBox := ![⟨⟨(-4801188),(-4801085)⟩,⟨(-1115086),(-1114983)⟩⟩,⟨⟨(-3742942),(-3742863)⟩,⟨28567,28647⟩⟩,⟨⟨(-2764658),(-2764597)⟩,⟨681366,681428⟩⟩,⟨⟨(-1930896),(-1930848)⟩,⟨990025,990073⟩⟩,⟨⟨(-1262807),(-1262770)⟩,⟨1072326,1072363⟩⟩,⟨⟨(-755270),(-755240)⟩,⟨1017565,1017594⟩⟩,⟨⟨(-389117),(-389094)⟩,⟨889872,889895⟩⟩,⟨⟨(-139366),(-139347)⟩,⟨732725,732744⟩⟩,⟨⟨19650,19665⟩,⟨573635,573650⟩⟩,⟨⟨111366,111379⟩,⟨428392,428405⟩⟩,⟨⟨155622,155634⟩,⟨304638,304649⟩⟩,⟨⟨168265,168275⟩,⟨204683,204693⟩⟩,⟨⟨161340,161348⟩,⟨127608,127616⟩⟩,⟨⟨143580,143587⟩,⟨70758,70766⟩⟩,⟨⟨121009,121015⟩,⟨30753,30759⟩⟩,⟨⟨97540,97545⟩,⟨4117,4123⟩⟩]
noncomputable def trans94_r5_12 : Fin 16 → CBox := ![⟨⟨75523,75527⟩,⟨(-12353),(-12349)⟩⟩,⟨⟨56198,56203⟩,⟨(-21414),(-21409)⟩⟩,⟨⟨40057,40062⟩,⟨(-25313),(-25308)⟩⟩,⟨⟨27118,27123⟩,⟨(-25805),(-25801)⟩⟩,⟨⟨17126,17131⟩,⟨(-24209),(-24204)⟩⟩,⟨⟨9684,9689⟩,⟨(-21473),(-21468)⟩⟩,⟨⟨4356,4360⟩,⟨(-18251),(-18247)⟩⟩,⟨⟨712,716⟩,⟨(-14973),(-14969)⟩⟩,⟨⟨(-1636),(-1632)⟩,⟨(-11898),(-11894)⟩⟩,⟨⟨(-3019),(-3015)⟩,⟨(-9167),(-9163)⟩⟩,⟨⟨(-3708),(-3704)⟩,⟨(-6838),(-6834)⟩⟩,⟨⟨(-3919),(-3915)⟩,⟨(-4918),(-4914)⟩⟩,⟨⟨(-3819),(-3815)⟩,⟨(-3381),(-3377)⟩⟩,⟨⟨(-3528),(-3524)⟩,⟨(-2185),(-2181)⟩⟩,⟨⟨(-3136),(-3132)⟩,⟨(-1278),(-1274)⟩⟩,⟨⟨(-2705),(-2701)⟩,⟨(-611),(-608)⟩⟩]
noncomputable def trans94_r5_13 : Fin 16 → CBox := ![⟨⟨(-2274),(-2270)⟩,⟨(-138),(-134)⟩⟩,⟨⟨(-1868),(-1864)⟩,⟨184,188⟩⟩,⟨⟨(-1503),(-1499)⟩,⟨390,393⟩⟩,⟨⟨(-1183),(-1180)⟩,⟨509,513⟩⟩,⟨⟨(-911),(-908)⟩,⟨566,569⟩⟩,⟨⟨(-683),(-680)⟩,⟨579,583⟩⟩,⟨⟨(-498),(-494)⟩,⟨562,566⟩⟩,⟨⟨(-348),(-345)⟩,⟨527,530⟩⟩,⟨⟨(-231),(-227)⟩,⟨481,485⟩⟩,⟨⟨(-138),(-135)⟩,⟨430,433⟩⟩,⟨⟨(-69),(-66)⟩,⟨378,381⟩⟩,⟨⟨(-17),(-14)⟩,⟨327,330⟩⟩,⟨⟨20,24⟩,⟨279,283⟩⟩,⟨⟨47,50⟩,⟨236,240⟩⟩,⟨⟨64,67⟩,⟨198,201⟩⟩,⟨⟨75,78⟩,⟨163,167⟩⟩]
noncomputable def trans94_r5_14 : Fin 16 → CBox := ![⟨⟨81,84⟩,⟨134,137⟩⟩,⟨⟨83,86⟩,⟨108,112⟩⟩,⟨⟨82,85⟩,⟨86,90⟩⟩,⟨⟨79,83⟩,⟨68,72⟩⟩,⟨⟨76,80⟩,⟨53,56⟩⟩,⟨⟨72,75⟩,⟨40,43⟩⟩,⟨⟨67,70⟩,⟨29,32⟩⟩,⟨⟨62,65⟩,⟨21,24⟩⟩,⟨⟨57,60⟩,⟨13,16⟩⟩,⟨⟨52,56⟩,⟨8,11⟩⟩,⟨⟨48,51⟩,⟨2,6⟩⟩,⟨⟨44,47⟩,⟨(-1),2⟩⟩,⟨⟨39,43⟩,⟨(-4),0⟩⟩,⟨⟨36,40⟩,⟨(-7),(-3)⟩⟩,⟨⟨33,36⟩,⟨(-8),(-5)⟩⟩,⟨⟨30,33⟩,⟨(-10),(-7)⟩⟩]
noncomputable def trans94_r5_15 : Fin 16 → CBox := ![⟨⟨27,30⟩,⟨(-11),(-8)⟩⟩,⟨⟨25,28⟩,⟨(-12),(-8)⟩⟩,⟨⟨23,26⟩,⟨(-12),(-9)⟩⟩,⟨⟨21,24⟩,⟨(-13),(-9)⟩⟩,⟨⟨19,22⟩,⟨(-13),(-10)⟩⟩,⟨⟨18,21⟩,⟨(-13),(-10)⟩⟩,⟨⟨17,20⟩,⟨(-14),(-11)⟩⟩,⟨⟨15,19⟩,⟨(-14),(-10)⟩⟩,⟨⟨14,17⟩,⟨(-14),(-11)⟩⟩,⟨⟨14,17⟩,⟨(-14),(-10)⟩⟩,⟨⟨13,16⟩,⟨(-14),(-11)⟩⟩,⟨⟨12,16⟩,⟨(-14),(-10)⟩⟩,⟨⟨12,16⟩,⟨(-14),(-10)⟩⟩,⟨⟨12,15⟩,⟨(-14),(-11)⟩⟩,⟨⟨12,15⟩,⟨(-14),(-11)⟩⟩,⟨⟨11,15⟩,⟨(-14),(-10)⟩⟩]
noncomputable def trans94_r5 : Fin 16 → Fin 16 → CBox := ![trans94_r5_0,trans94_r5_1,trans94_r5_2,trans94_r5_3,trans94_r5_4,trans94_r5_5,trans94_r5_6,trans94_r5_7,trans94_r5_8,trans94_r5_9,trans94_r5_10,trans94_r5_11,trans94_r5_12,trans94_r5_13,trans94_r5_14,trans94_r5_15]
noncomputable def trans94 : Fin 6 → Fin 16 → Fin 16 → CBox := ![trans94_r0,trans94_r1,trans94_r2,trans94_r3,trans94_r4,trans94_r5]
noncomputable def trans95Expr (j : Fin 6) (i k : Fin 16) : CBox := (trans94 j i k).mul (transStep j i k)
noncomputable def trans95_r0_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r0 : Fin 16 → Fin 16 → CBox := ![trans95_r0_0,trans95_r0_1,trans95_r0_2,trans95_r0_3,trans95_r0_4,trans95_r0_5,trans95_r0_6,trans95_r0_7,trans95_r0_8,trans95_r0_9,trans95_r0_10,trans95_r0_11,trans95_r0_12,trans95_r0_13,trans95_r0_14,trans95_r0_15]
noncomputable def trans95_r1_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r1 : Fin 16 → Fin 16 → CBox := ![trans95_r1_0,trans95_r1_1,trans95_r1_2,trans95_r1_3,trans95_r1_4,trans95_r1_5,trans95_r1_6,trans95_r1_7,trans95_r1_8,trans95_r1_9,trans95_r1_10,trans95_r1_11,trans95_r1_12,trans95_r1_13,trans95_r1_14,trans95_r1_15]
noncomputable def trans95_r2_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r2 : Fin 16 → Fin 16 → CBox := ![trans95_r2_0,trans95_r2_1,trans95_r2_2,trans95_r2_3,trans95_r2_4,trans95_r2_5,trans95_r2_6,trans95_r2_7,trans95_r2_8,trans95_r2_9,trans95_r2_10,trans95_r2_11,trans95_r2_12,trans95_r2_13,trans95_r2_14,trans95_r2_15]
noncomputable def trans95_r3_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r3 : Fin 16 → Fin 16 → CBox := ![trans95_r3_0,trans95_r3_1,trans95_r3_2,trans95_r3_3,trans95_r3_4,trans95_r3_5,trans95_r3_6,trans95_r3_7,trans95_r3_8,trans95_r3_9,trans95_r3_10,trans95_r3_11,trans95_r3_12,trans95_r3_13,trans95_r3_14,trans95_r3_15]
noncomputable def trans95_r4_0 : Fin 16 → CBox := ![⟨⟨(-1),3⟩,⟨7,10⟩⟩,⟨⟨(-1),3⟩,⟨7,10⟩⟩,⟨⟨(-1),3⟩,⟨7,10⟩⟩,⟨⟨(-1),3⟩,⟨7,10⟩⟩,⟨⟨(-1),3⟩,⟨6,10⟩⟩,⟨⟨0,3⟩,⟨7,10⟩⟩,⟨⟨0,3⟩,⟨6,9⟩⟩,⟨⟨0,3⟩,⟨6,9⟩⟩,⟨⟨0,3⟩,⟨6,9⟩⟩,⟨⟨0,4⟩,⟨5,9⟩⟩,⟨⟨0,4⟩,⟨4,8⟩⟩,⟨⟨1,4⟩,⟨4,8⟩⟩,⟨⟨1,4⟩,⟨4,7⟩⟩,⟨⟨1,4⟩,⟨4,7⟩⟩,⟨⟨1,4⟩,⟨3,6⟩⟩,⟨⟨1,4⟩,⟨3,6⟩⟩]
noncomputable def trans95_r4_1 : Fin 16 → CBox := ![⟨⟨1,4⟩,⟨2,5⟩⟩,⟨⟨1,4⟩,⟨2,5⟩⟩,⟨⟨1,4⟩,⟨1,5⟩⟩,⟨⟨1,4⟩,⟨1,4⟩⟩,⟨⟨1,4⟩,⟨1,4⟩⟩,⟨⟨1,4⟩,⟨0,4⟩⟩,⟨⟨1,4⟩,⟨0,3⟩⟩,⟨⟨1,4⟩,⟨0,3⟩⟩,⟨⟨0,4⟩,⟨(-1),3⟩⟩,⟨⟨0,3⟩,⟨(-1),2⟩⟩,⟨⟨0,3⟩,⟨(-1),2⟩⟩,⟨⟨0,3⟩,⟨(-1),2⟩⟩,⟨⟨0,3⟩,⟨(-1),2⟩⟩,⟨⟨0,3⟩,⟨(-1),2⟩⟩,⟨⟨0,3⟩,⟨(-2),1⟩⟩,⟨⟨(-1),3⟩,⟨(-2),1⟩⟩]
noncomputable def trans95_r4_2 : Fin 16 → CBox := ![⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩]
noncomputable def trans95_r4_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩]
noncomputable def trans95_r4_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans95_r4 : Fin 16 → Fin 16 → CBox := ![trans95_r4_0,trans95_r4_1,trans95_r4_2,trans95_r4_3,trans95_r4_4,trans95_r4_5,trans95_r4_6,trans95_r4_7,trans95_r4_8,trans95_r4_9,trans95_r4_10,trans95_r4_11,trans95_r4_12,trans95_r4_13,trans95_r4_14,trans95_r4_15]
noncomputable def trans95_r5_0 : Fin 16 → CBox := ![⟨⟨(-14622362418474617998783),(-14622360345644682478407)⟩,⟨10312930573523987526108,10312932646353923046491⟩⟩,⟨⟨(-14546886214853747535948),(-14546884145922485373358)⟩,⟨10327756016960560038646,10327758085891822201242⟩⟩,⟨⟨(-14396474345560209500108),(-14396472284408585540026)⟩,⟨10356569259488580321655,10356571320640204281743⟩⟩,⟨⟨(-14172212744689865922195),(-14172210695156418094057)⟩,⟨10397716100573831474183,10397718150107279302328⟩⟩,⟨⟨(-13875741895116258191978),(-13875739860976422158881)⟩,⟨10448767614952649574519,10448769649092485607623⟩⟩,⟨⟨(-13509269173349686472142),(-13509267158295519802191)⟩,⟨10506582031405640459056,10506584046459807129013⟩⟩,⟨⟨(-13075582795936873154734),(-13075580803557712271935)⟩,⟨10567385600309026770378,10567387592688187653184⟩⟩,⟨⟨(-12578065361551749817292),(-12578063395315396572594)⟩,⟨10626871014351827687607,10626872980588180932311⟩⟩,⟨⟨(-12020704662402963431718),(-12020702725638532118315)⟩,⟨10680311555107539986904,10680313491871971300313⟩⟩,⟨⟨(-11408099231276112919991),(-11408097327157049467737)⟩,⟨10722688735348531466589,10722690639467594918849⟩⟩,⟨⟨(-10745456011487003551972),(-10745454143016197356081)⟩,⟨10748830800686678441866,10748832669157484637763⟩⟩,⟨⟨(-10038577597097988743430),(-10038575766936814296545)⟩,⟨10753559055986680475903,10753560886147854922793⟩⟩,⟨⟨(-9293836695014113822115),(-9293834905779983394244)⟩,⟨10731838608386140742164,10731840397620271170040⟩⟩,⟨⟨(-8518135811187290845396),(-8518134065291198079762)⟩,⟨10678929786592539263197,10678931532488632028835⟩⟩,⟨⟨(-7718850649411982759295),(-7718848949053182820061)⟩,⟨10590536231381120442762,10590537931739920382000⟩⟩,⟨⟨(-6903756325485040149550),(-6903754672639781784082)⟩,⟨10462945472356746767308,10462947125202005132779⟩⟩]
noncomputable def trans95_r5_1 : Fin 16 → CBox := ![⟨⟨(-6080936217610383113380),(-6080934614031881082662)⟩,⟨10293157738128122003268,10293159341706624033989⟩⟩,⟨⟨(-5258674071599344058127),(-5258672518807091866053)⟩,⟨10078998809690045631363,10079000362482297823440⟩⟩,⟨⟨(-4445330823343757087732),(-4445329322629853074036)⟩,⟨9819212937991914621654,9819214438705818635352⟩⟩,⟨⟨(-3649208453802146860529),(-3649207006222036874246)⟩,⟨9513532217998028182870,9513533665578138169155⟩⟩,⟨⟨(-2878404011712747757619),(-2878402618097100025126)⟩,⟨9162719348124266728281,9162720741739914460776⟩⟩,⟨⟨(-2140657683314740083090),(-2140656344259385465475)⟩,⟨8768581402081725584679,8768582741137080202294⟩⟩,⟨⟨(-1443199412986931824702),(-1443198128872770019557)⟩,⟨8333953087490883510402,8333954371605045315548⟩⟩,⟨⟨(-792599043526900787125),(-792597814505334206350)⟩,⟨7862648939427170952684,7862650168448737533460⟩⟩,⟨⟨(-194625213632336002742),(-194624039655313443906)⟩,⟨7359384965866632431662,7359386139843654990498⟩⟩,⟨⟨345881704731851257168,345882823920180498268⟩,⟨6829671384736570939896,6829672503924900180996⟩⟩,⟨⟨825117544086986635470,825118608922644486572⟩,⟨6279679221801252616746,6279680286636910467846⟩⟩,⟨⟨1240398516013538941544,1240399527124153209438⟩,⟨5716084621552290154497,5716085632662904422390⟩⟩,⟨⟨1590217674310244654103,1590218632479449233127⟩,⟨5145895705203322352457,5145896663372526931480⟩⟩,⟨⟨1874270631296198454047,1874271537508865757716⟩,⟨4576267635958679236516,4576268542171346540184⟩⟩,⟨⟨2093448594481096757501,2093449449887444605815⟩,⟨4014312172752212631508,4014313028158560479820⟩⟩,⟨⟨2249798036213870066866,2249798842035673401141⟩,⟨3466908366382835379651,3466909172204638713923⟩⟩]
noncomputable def trans95_r5_2 : Fin 16 → CBox := ![⟨⟨2346447640839477411002,2346448398399393219767⟩,⟨2940521145655272191207,2940521903215187999971⟩⟩,⟨⟨2387504527467197839947,2387505238211025002223⟩,⟨2441034337793901606828,2441035048537728769104⟩⟩,⟨⟨2377923051742420047919,2377923717189270530249⟩,⟨1973604164008468890269,1973604829455319372598⟩⟩,⟨⟨2323350677826447131655,2323351299587033629186⟩,⟨1542538462477006503812,1542539084237593001342⟩⟩,⟨⟨2229956416432028703702,2229956996166698109624⟩,⟨1151205848361236926915,1151206428095906332835⟩⟩,⟨⟨2104248087661542844730,2104248627126297762009⟩,⟨801977769600136020344,801978309064890937623⟩⟩,⟨⟨1952885143982323373755,1952885644917560727019⟩,⟨496205019319053285656,496205520254290638919⟩⟩,⟨⟨1782493947231136470743,1782494411420308177130⟩,⟨234228789581373922568,234229253770545628955⟩⟩,⟨⟨1599492223467011721524,1599492652687996394095⟩,⟨15424875172222137265,15425304393206809836⟩⟩,⟨⟨1409928925183778287310,1409929321251363120420⟩,⟨(-161721764209902194340),(-161721368142317361230)⟩⟩,⟨⟨1219344939650887364449,1219345304340402758290⟩,⟨(-299516123060401079896),(-299515758370885686055)⟩⟩,⟨⟨1032659036595603260137,1032659371682522164179⟩,⟨(-400931021765801381737),(-400930686678882477696)⟩⟩,⟨⟨854082208481974357808,854082515701877273227⟩,⟨(-469469562058577317105),(-469469254838674401685)⟩⟩,⟨⟨687062190793481711749,687062471864340604580⟩,⟨(-509018449979593890280),(-509018168908734997448)⟩⟩,⟨⟨534258536669003887044,534258793252428918615⟩,⟨(-523698595283537812335),(-523698338700112780763)⟩⟩,⟨⟨397547237818079309965,397547471543780861562⟩,⟨(-517719196511710156129),(-517718962786008604532)⟩⟩]
noncomputable def trans95_r5_3 : Fin 16 → CBox := ![⟨⟨278052608694949331245,278052821123930990227⟩,⟨(-495241016171469219036),(-495240803742487560053)⟩⟩,⟨⟨176203049948064092747,176203242604059035928⟩,⟨(-460253780497332402336),(-460253587841337459155)⟩⟩,⟨⟨91806436099912679548,91806610430337558579⟩,⟨(-416471656114027993717),(-416471481783603114685)⟩⟩,⟨⟨24140269132642702261,24140426535901258220⟩,⟨(-367249627789324124269),(-367249470386065568310)⟩⟩,⟨⟨(-27948573978271812073),(-27948432183287039533)⟩,⟨(-315522397936837007928),(-315522256141852235388)⟩⟩,⟨⟨(-65939694924588706300),(-65939567470110988263)⟩,⟨(-263766223770968512563),(-263766096316490794526)⟩⟩,⟨⟨(-91535572248620676965),(-91535457947813395982)⟩,⟨(-213982970574762786050),(-213982856273955505067)⟩⟩,⟨⟨(-106562954371443327476),(-106562852094010866029)⟩,⟨(-167704651806045052248),(-167704549528612590801)⟩⟩,⟨⟨(-112883008847739846626),(-112882917543007972635)⟩,⟨(-126015897329426507798),(-126015806024694633807)⟩⟩,⟨⟨(-112313160842623447491),(-112313079514032184009)⟩,⟨(-89591175651150950750),(-89591094322559687268)⟩⟩,⟨⟨(-106562645796815877820),(-106562573503156948106)⟩,⟨(-58743212492356231523),(-58743140198697301809)⟩⟩,⟨⟨(-97182875441387000932),(-97182811177682906344)⟩,⟨(-33478899374829099742),(-33478835111125005155)⟩⟩,⟨⟨(-85532828968031382291),(-85532771977203024408)⟩,⟨(-13559057901011842442),(-13559000910183484559)⟩⟩,⟨⟨(-72758884174426519289),(-72758833745312797409)⟩,⟨1441306178286000826,1441356607399722705⟩⟩,⟨⟨(-59787831797005231380),(-59787787279870394865)⟩,⟨12075201267179440243,12075245784314276758⟩⟩,⟨⟨(-47331302530046709844),(-47331263319895398141)⟩,⟨18970701735475511081,18970740945626822784⟩⟩]
noncomputable def trans95_r5_4 : Fin 16 → CBox := ![⟨⟨(-35899489327399320082),(-35899454875017853817)⟩,⟨22784647700430292005,22784682152811758271⟩⟩,⟨⟨(-25821871304960797177),(-25821841100531420231)⟩,⟨24164158243634548304,24164188448063925250⟩⟩,⟨⟨(-17272628141282162531),(-17272601725013784095)⟩,⟨23716515682236139666,23716542098504518102⟩⟩,⟨⟨(-10298555730412435945),(-10298532679420204905)⟩,⟨21987427066023722668,21987450117015953708⟩⟩,⟨⟨(-4847527445750638296),(-4847507380744998871)⟩,⟨19447201851632776728,19447221916638416153⟩⟩,⟨⟨(-795859869022700777),(-795842442363359017)⟩,⟨16484019324701673069,16484036751361014830⟩⟩,⟨⟨2026695700018618596,2026710798151390285⟩,⟨13403204610433935939,13403219708566707628⟩⟩,⟨⟨3815235181961446106,3815248233061021170⟩,⟨10431287236610306254,10431300287709881318⟩⟩,⟨⟨4771788014443736792,4771799268031422300⟩,⟨7723573322417772753,7723584576005458261⟩⟩,⟨⟨5091404051459804892,5091413733362177980⟩,⟨5374007160220274911,5374016842122647998⟩⟩,⟨⟨4952153264500303840,4952161573814743648⟩,⟨3426212307263706054,3426220616578145862⟩⟩,⟨⟨4508727147370065809,4508734262607569791⟩,⟨1884765918278241476,1884773033515745457⟩⟩,⟨⟨3889172509321330613,3889178586584888825⟩,⟨725952775777231025,725958853040789237⟩⟩,⟨⟨3194193695894373090,3194198875468948670⟩,⟨(-92551736950469729),(-92546557375894149)⟩⟩,⟨⟨2498422543592559096,2498426947153689725⟩,⟨(-623423687826783206),(-623419284265652576)⟩⟩,⟨⟨1853067384039757800,1853071119339069652⟩,⟨(-923033716990229569),(-923029981690917717)⟩⟩]
noncomputable def trans95_r5_5 : Fin 16 → CBox := ![⟨⟨1289402338213907236,1289405498477639507⟩,⟨(-1046416937655726075),(-1046413777391993804)⟩⟩,⟨⟨822634195870644399,822636863852990808⟩,⟨(-1043777717758502163),(-1043775049776155754)⟩⟩,⟨⟨455775174851873226,455777422106508658⟩,⟨(-958353939200203107),(-958351691945567674)⟩⟩,⟨⟨183245634985958761,183247523566118800⟩,⟨(-825414558175491931),(-825412669595331892)⟩⟩,⟨⟨(-5976836942636402),(-5975253918591398)⟩,⟨(-672142480449305470),(-672140897425260466)⟩⟩,⟨⟨(-125762895237399515),(-125761571224611410)⟩,⟨(-518156809314671111),(-518155485301883006)⟩⟩,⟨⟨(-190823389629254972),(-190822285094614182)⟩,⟨(-376448490905353597),(-376447386370712807)⟩⟩,⟨⟨(-215266443025045873),(-215265523656790095)⟩,⟨(-254535333203178915),(-254534413834923138)⟩⟩,⟨⟨(-211660905540137540),(-211660142312264303)⟩,⟨(-155680751097223348),(-155679987869350111)⟩⟩,⟨⟨(-190524885851294199),(-190524253232048468)⟩,⟨(-80060709908921311),(-80060077289675580)⟩⟩,⟨⟨(-160148241242168232),(-160147718157621578)⟩,⟨(-25801478296880937),(-25800955212334282)⟩⟩,⟨⟨(-126658243568060217),(-126657812011485095)⟩,⟨10155601041050763,10156032597625885⟩⟩,⟨⟨(-94245300680512853),(-94244945572671111)⟩,⟨31378630952851889,31378986060693631⟩⟩,⟨⟨(-65477950608159666),(-65477659027247126)⟩,⟨41454484855523231,41454776436435771⟩⟩,⟨⟨(-41650964552664750),(-41650725752229096)⟩,⟨43664244755716329,43664483556151984⟩⟩,⟨⟨(-23125394718004529),(-23125199533243433)⟩,⟨40797747331945003,40797942516706099⟩⟩]
noncomputable def trans95_r5_6 : Fin 16 → CBox := ![⟨⟨(-9633354513042022),(-9633195395615106)⟩,⟨35076823220461007,35076982337887924⟩⟩,⟨⟨(-532311945990033),(-532182498495984)⟩,⟨28157138513016168,28157267960510217⟩⟩,⟨⟨4996775063410909,4996880106715773⟩,⟨21181454013715799,21181559057020663⟩⟩,⟨⟨7806155176304465,7806240236346224⟩,⟨14861542815217394,14861627875259152⟩⟩,⟨⟨8686889541442470,8686958239223303⟩,⟨9571076910181446,9571145607962279⟩⟩,⟨⟨8314911234872642,8314966605436338⟩,⟨5436829714237980,5436885084801677⟩⟩,⟨⟨7228190428109907,7228234943016748⟩,⟨2420085239100608,2420129754007450⟩⟩,⟨⟨5825954650508965,5825990364532806⟩,⟨383922044692841,383957758716682⟩⟩,⟨⟨4381981239252973,4382009855834791⟩,⟨(-855056929323455),(-855028312741638)⟩⟩,⟨⟨3065454226859452,3065477122844209⟩,⟨(-1489940928051934),(-1489918032067177)⟩⟩,⟨⟨1964478645473036,1964496918330380⟩,⟨(-1699802455989212),(-1699784183131869)⟩⟩,⟨⟨1108868884406900,1108883438869669⟩,⟨(-1636560902952345),(-1636546348489576)⟩⟩,⟨⟨490147815793659,490159378742808⟩,⟨(-1419764394354720),(-1419752831405571)⟩⟩,⟨⟨77746788012940,77755957431977⟩,⟨(-1136809171699199),(-1136800002280162)⟩⟩,⟨⟨(-168830005363699),(-168822751897723)⟩,⟨(-846481589288821),(-846474335822844)⟩⟩,⟨⟨(-291600476723292),(-291594749250229)⟩,⟨(-584159504990946),(-584153777517882)⟩⟩]
noncomputable def trans95_r5_7 : Fin 16 → CBox := ![⟨⟨(-328889426177783),(-328884915193500)⟩,⟨(-367468455697497),(-367463944713214)⟩⟩,⟨⟨(-312611284891572),(-312607737806580)⟩,⟨(-201602797696797),(-201599250611805)⟩⟩,⟨⟨(-267357099539864),(-267354316564511)⟩,⟨(-83864412257703),(-83861629282350)⟩⟩,⟨⟨(-210666259717466),(-210664080112150)⟩,⟨(-7231855311896),(-7229675706580)⟩⟩,⟨⟨(-153976836404144),(-153975133508388)⟩,⟨37046748439714,37048451335470⟩⟩,⟨⟨(-103873740416351),(-103872412108494)⟩,⟨57732589582883,57733917890740⟩⟩,⟨⟨(-63372594132946),(-63371560436050)⟩,⟨62586388751519,62587422448415⟩⟩,⟨⟨(-33078599204177),(-33077796100181)⟩,⟨57893597020975,57894400124971⟩⟩,⟨⟨(-12138978506550),(-12138355573322)⟩,⟨48358682338638,48359305271866⟩⟩,⟨⟨1035532600572,1036015213181⟩,⟨37227803168640,37228285781249⟩⟩,⟨⟨8267894725178,8268267783580⟩,⟨26530441835697,26530814894099⟩⟩,⟨⟨11297977605108,11298265544719⟩,⟨17361844509890,17362132449501⟩⟩,⟨⟨11610820189150,11611041919111⟩,⟨10155763504876,10155985234836⟩⟩,⟨⟨10368927675471,10369098208118⟩,⟨4919220349542,4919390882190⟩⟩,⟨⟨8412436043159,8412566919850⟩,⟨1417401575949,1417532452641⟩⟩,⟨⟨6298110795114,6298211101682⟩,⟨(-692216860842),(-692116554274)⟩⟩]
noncomputable def trans95_r5_8 : Fin 16 → CBox := ![⟨⟨4355789079065,4355865789621⟩,⟨(-1770919494125),(-1770842783568)⟩⟩,⟨⟨2747880570558,2747939202201⟩,⟨(-2146294686242),(-2146236054599)⟩⟩,⟨⟨1523335427856,1523380150275⟩,⟨(-2086863622027),(-2086818899608)⟩⟩,⟨⟨661863089953,661897162532⟩,⟨(-1795122440321),(-1795088367742)⟩⟩,⟨⟨107210457260,107236362316⟩,⟨(-1411809078457),(-1411783173400)⟩⟩,⟨⟨(-209822342726),(-209802666445)⟩,⟨(-1025942634359),(-1025922958078)⟩⟩,⟨⟨(-356970993767),(-356956073155)⟩,⟨(-686844628789),(-686829708177)⟩⟩,⟨⟨(-392696562541),(-392685258280)⟩,⟨(-415765782592),(-415754478331)⟩⟩,⟨⟨(-363026153680),(-363017606360)⟩,⟨(-215836603096),(-215828055776)⟩⟩,⟨⟨(-301371711585),(-301365253543)⟩,⟨(-79837147466),(-79830689424)⟩⟩,⟨⟨(-230019826229),(-230014954356)⟩,⟨4219944286,4224816160⟩⟩,⟨⟨(-162355653168),(-162351980789)⟩,⟨49419475183,49423147562⟩⟩,⟨⟨(-105209082024),(-105206318790)⟩,⟨67792509634,67795272868⟩⟩,⟨⟨(-60969931714),(-60967853498)⟩,⟨69272898105,69274976320⟩⟩,⟨⟨(-29307145046),(-29305584506)⟩,⟨61393847618,61395408158⟩⟩,⟨⟨(-8452077384),(-8450906188)⟩,⟨49427909710,49429080906⟩⟩]
noncomputable def trans95_r5_9 : Fin 16 → CBox := ![⟨⟨3920128342,3921005841⟩,⟨36751083148,36751960647⟩⟩,⟨⟨10140847140,10141504431⟩,⟨25282366452,25283023743⟩⟩,⟨⟨12249012165,12249503822⟩,⟨15908015178,15908506835⟩⟩,⟨⟨11866529735,11866897369⟩,⟨8843085730,8843453364⟩⟩,⟨⟨10184134209,10184408699⟩,⟨3912622645,3912897136⟩⟩,⟨⟨8008773413,8008978343⟩,⟨753292788,753497718⟩⟩,⟨⟨5838132543,5838285355⟩,⟨(-1053816246),(-1053663434)⟩⟩,⟨⟨3940218151,3940332087⟩,⟨(-1904558228),(-1904444292)⟩⟩,⟨⟨2425454010,2425538846⟩,⟨(-2132338391),(-2132253555)⟩⟩,⟨⟨1305502104,1305565287⟩,⟨(-1994879127),(-1994815944)⟩⟩,⟨⟨537417207,537464218⟩,⟨(-1676726694),(-1676679684)⟩⟩,⟨⟨54280461,54315443⟩,⟨(-1299881581),(-1299846600)⟩⟩,⟨⟨(-215328772),(-215302769)⟩,⟨(-937422414),(-937396411)⟩⟩,⟨⟨(-336323001),(-336303663)⟩,⟨(-626993812),(-626974473)⟩⟩,⟨⟨(-362026011),(-362011640)⟩,⟨(-382502456),(-382488086)⟩⟩,⟨⟨(-332908141),(-332897404)⟩,⟨(-203368347),(-203357610)⟩⟩]
noncomputable def trans95_r5_10 : Fin 16 → CBox := ![⟨⟨(-277520216),(-277512196)⟩,⟨(-81295978),(-81287959)⟩⟩,⟨⟨(-214483586),(-214477591)⟩,⟨(-4864880),(-4858885)⟩⟩,⟨⟨(-154792340),(-154787862)⟩,⟨37623230,37627709⟩⟩,⟨⟨(-103992641),(-103989291)⟩,⟨56585369,56588719⟩⟩,⟨⟨(-64023175),(-64020672)⟩,⟨60480786,60483289⟩⟩,⟨⟨(-34645003),(-34643130)⟩,⟨55689576,55691449⟩⟩,⟨⟨(-14474456),(-14473055)⟩,⟨46702449,46703850⟩⟩,⟨⟨(-1676376),(-1675327)⟩,⟨36452863,36453912⟩⟩,⟨⟨5609379,5610165⟩,⟨26684107,26684892⟩⟩,⟨⟨9036075,9036664⟩,⟨18289922,18290511⟩⟩,⟨⟨9950462,9950905⟩,⟨11599366,11599809⟩⟩,⟨⟨9375815,9376148⟩,⟨6597258,6597591⟩⟩,⟨⟨8041194,8041446⟩,⟨3083561,3083813⟩⟩,⟨⟨6431870,6432060⟩,⟨780959,781149⟩⟩,⟨⟨4845039,4845183⟩,⟨(-598135),(-597991)⟩⟩,⟨⟨3441748,3441859⟩,⟨(-1314234),(-1314124)⟩⟩]
noncomputable def trans95_r5_11 : Fin 16 → CBox := ![⟨⟨2290657,2290740⟩,⟨(-1583739),(-1583656)⟩⟩,⟨⟨1402282,1402347⟩,⟨(-1574780),(-1574715)⟩⟩,⟨⟨754166,754216⟩,⟨(-1410446),(-1410396)⟩⟩,⟨⟨308230,308269⟩,⟨(-1175624),(-1175585)⟩⟩,⟨⟨21961,21991⟩,⟨(-924983),(-924953)⟩⟩,⟨⟨(-145022),(-144998)⟩,⟨(-690671),(-690647)⟩⟩,⟨⟨(-227615),(-227596)⟩,⟨(-488981),(-488962)⟩⟩,⟨⟨(-253997),(-253981)⟩,⟨(-325721),(-325705)⟩⟩,⟨⟨(-245684),(-245671)⟩,⟨(-200281),(-200268)⟩⟩,⟨⟨(-218265),(-218254)⟩,⟨(-108552),(-108541)⟩⟩,⟨⟨(-182440),(-182430)⟩,⟨(-44889),(-44880)⟩⟩,⟨⟨(-145093),(-145084)⟩,⟨(-3367),(-3359)⟩⟩,⟨⟨(-110290),(-110283)⟩,⟨21509,21517⟩⟩,⟨⟨(-80112),(-80105)⟩,⟨34452,34458⟩⟩,⟨⟨(-55318),(-55313)⟩,⟨39272,39278⟩⟩,⟨⟨(-35853),(-35848)⟩,⟨38906,38912⟩⟩]
noncomputable def trans95_r5_12 : Fin 16 → CBox := ![⟨⟨(-21199),(-21195)⟩,⟨35519,35523⟩⟩,⟨⟨(-10631),(-10626)⟩,⟨30630,30635⟩⟩,⟨⟨(-3365),(-3361)⟩,⟨25257,25262⟩⟩,⟨⟨1337,1342⟩,⟨20033,20038⟩⟩,⟨⟨4127,4132⟩,⟨15318,15323⟩⟩,⟨⟨5549,5554⟩,⟨11278,11283⟩⟩,⟨⟨6034,6038⟩,⟨7959,7963⟩⟩,⟨⟨5913,5917⟩,⟨5327,5331⟩⟩,⟨⟨5433,5437⟩,⟨3309,3313⟩⟩,⟨⟨4766,4770⟩,⟨1813,1817⟩⟩,⟨⟨4031,4035⟩,⟨745,749⟩⟩,⟨⟨3306,3310⟩,⟨15,19⟩⟩,⟨⟨2637,2640⟩,⟨(-455),(-451)⟩⟩,⟨⟨2045,2049⟩,⟨(-731),(-727)⟩⟩,⟨⟨1541,1545⟩,⟨(-868),(-864)⟩⟩,⟨⟨1124,1128⟩,⟨(-909),(-905)⟩⟩]
noncomputable def trans95_r5_13 : Fin 16 → CBox := ![⟨⟨787,791⟩,⟨(-886),(-882)⟩⟩,⟨⟨522,526⟩,⟨(-823),(-819)⟩⟩,⟨⟨319,323⟩,⟨(-739),(-736)⟩⟩,⟨⟨167,170⟩,⟨(-646),(-643)⟩⟩,⟨⟨56,59⟩,⟨(-552),(-549)⟩⟩,⟨⟨(-23),(-19)⟩,⟨(-463),(-459)⟩⟩,⟨⟨(-75),(-71)⟩,⟨(-381),(-378)⟩⟩,⟨⟨(-108),(-104)⟩,⟨(-308),(-305)⟩⟩,⟨⟨(-126),(-123)⟩,⟨(-246),(-242)⟩⟩,⟨⟨(-134),(-131)⟩,⟨(-192),(-188)⟩⟩,⟨⟨(-135),(-131)⟩,⟨(-147),(-144)⟩⟩,⟨⟨(-130),(-127)⟩,⟨(-110),(-106)⟩⟩,⟨⟨(-123),(-119)⟩,⟨(-80),(-76)⟩⟩,⟨⟨(-113),(-110)⟩,⟨(-55),(-52)⟩⟩,⟨⟨(-102),(-99)⟩,⟨(-36),(-33)⟩⟩,⟨⟨(-92),(-88)⟩,⟨(-21),(-18)⟩⟩]
noncomputable def trans95_r5_14 : Fin 16 → CBox := ![⟨⟨(-81),(-78)⟩,⟨(-9),(-6)⟩⟩,⟨⟨(-72),(-68)⟩,⟨(-1),2⟩⟩,⟨⟨(-63),(-59)⟩,⟨5,9⟩⟩,⟨⟨(-55),(-51)⟩,⟨10,13⟩⟩,⟨⟨(-47),(-44)⟩,⟨13,17⟩⟩,⟨⟨(-40),(-37)⟩,⟨16,19⟩⟩,⟨⟨(-34),(-31)⟩,⟨17,20⟩⟩,⟨⟨(-30),(-26)⟩,⟨17,20⟩⟩,⟨⟨(-25),(-22)⟩,⟨18,21⟩⟩,⟨⟨(-22),(-18)⟩,⟨17,21⟩⟩,⟨⟨(-18),(-15)⟩,⟨17,20⟩⟩,⟨⟨(-15),(-12)⟩,⟨17,20⟩⟩,⟨⟨(-13),(-9)⟩,⟨15,19⟩⟩,⟨⟨(-11),(-7)⟩,⟨15,19⟩⟩,⟨⟨(-9),(-6)⟩,⟨14,17⟩⟩,⟨⟨(-7),(-4)⟩,⟨14,17⟩⟩]
noncomputable def trans95_r5_15 : Fin 16 → CBox := ![⟨⟨(-6),(-3)⟩,⟨13,16⟩⟩,⟨⟨(-6),(-2)⟩,⟨12,15⟩⟩,⟨⟨(-5),(-1)⟩,⟨11,14⟩⟩,⟨⟨(-4),0⟩,⟨11,14⟩⟩,⟨⟨(-3),0⟩,⟨10,13⟩⟩,⟨⟨(-3),0⟩,⟨10,13⟩⟩,⟨⟨(-2),1⟩,⟨10,13⟩⟩,⟨⟨(-2),2⟩,⟨8,12⟩⟩,⟨⟨(-1),2⟩,⟨8,11⟩⟩,⟨⟨(-1),2⟩,⟨8,11⟩⟩,⟨⟨(-1),2⟩,⟨8,11⟩⟩,⟨⟨(-1),3⟩,⟨7,11⟩⟩,⟨⟨(-1),3⟩,⟨7,11⟩⟩,⟨⟨0,3⟩,⟨7,11⟩⟩,⟨⟨0,3⟩,⟨7,11⟩⟩,⟨⟨(-1),3⟩,⟨7,11⟩⟩]
noncomputable def trans95_r5 : Fin 16 → Fin 16 → CBox := ![trans95_r5_0,trans95_r5_1,trans95_r5_2,trans95_r5_3,trans95_r5_4,trans95_r5_5,trans95_r5_6,trans95_r5_7,trans95_r5_8,trans95_r5_9,trans95_r5_10,trans95_r5_11,trans95_r5_12,trans95_r5_13,trans95_r5_14,trans95_r5_15]
noncomputable def trans95 : Fin 6 → Fin 16 → Fin 16 → CBox := ![trans95_r0,trans95_r1,trans95_r2,trans95_r3,trans95_r4,trans95_r5]
noncomputable def trans96Expr (j : Fin 6) (i k : Fin 16) : CBox := (trans95 j i k).mul (transStep j i k)
noncomputable def trans98_r0_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r0 : Fin 16 → Fin 16 → CBox := ![trans98_r0_0,trans98_r0_1,trans98_r0_2,trans98_r0_3,trans98_r0_4,trans98_r0_5,trans98_r0_6,trans98_r0_7,trans98_r0_8,trans98_r0_9,trans98_r0_10,trans98_r0_11,trans98_r0_12,trans98_r0_13,trans98_r0_14,trans98_r0_15]
noncomputable def trans98_r1_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r1 : Fin 16 → Fin 16 → CBox := ![trans98_r1_0,trans98_r1_1,trans98_r1_2,trans98_r1_3,trans98_r1_4,trans98_r1_5,trans98_r1_6,trans98_r1_7,trans98_r1_8,trans98_r1_9,trans98_r1_10,trans98_r1_11,trans98_r1_12,trans98_r1_13,trans98_r1_14,trans98_r1_15]
noncomputable def trans98_r2_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r2 : Fin 16 → Fin 16 → CBox := ![trans98_r2_0,trans98_r2_1,trans98_r2_2,trans98_r2_3,trans98_r2_4,trans98_r2_5,trans98_r2_6,trans98_r2_7,trans98_r2_8,trans98_r2_9,trans98_r2_10,trans98_r2_11,trans98_r2_12,trans98_r2_13,trans98_r2_14,trans98_r2_15]
noncomputable def trans98_r3_0 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_1 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_2 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_3 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r3 : Fin 16 → Fin 16 → CBox := ![trans98_r3_0,trans98_r3_1,trans98_r3_2,trans98_r3_3,trans98_r3_4,trans98_r3_5,trans98_r3_6,trans98_r3_7,trans98_r3_8,trans98_r3_9,trans98_r3_10,trans98_r3_11,trans98_r3_12,trans98_r3_13,trans98_r3_14,trans98_r3_15]
noncomputable def trans98_r4_0 : Fin 16 → CBox := ![⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩]
noncomputable def trans98_r4_1 : Fin 16 → CBox := ![⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-2),2⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-2),2⟩,⟨(-2),1⟩⟩]
noncomputable def trans98_r4_2 : Fin 16 → CBox := ![⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_3 : Fin 16 → CBox := ![⟨⟨(-1),2⟩,⟨(-1),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),2⟩,⟨(-2),1⟩⟩,⟨⟨(-1),1⟩,⟨(-2),1⟩⟩,⟨⟨(-1),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-2),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),1⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-2),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),1⟩,⟨(-1),2⟩⟩,⟨⟨(-1),2⟩,⟨(-1),2⟩⟩]
noncomputable def trans98_r4_4 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_5 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_6 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_7 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_8 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_9 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_10 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_11 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_12 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_13 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_14 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4_15 : Fin 16 → CBox := ![⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩,⟨⟨(-1),1⟩,⟨(-1),1⟩⟩]
noncomputable def trans98_r4 : Fin 16 → Fin 16 → CBox := ![trans98_r4_0,trans98_r4_1,trans98_r4_2,trans98_r4_3,trans98_r4_4,trans98_r4_5,trans98_r4_6,trans98_r4_7,trans98_r4_8,trans98_r4_9,trans98_r4_10,trans98_r4_11,trans98_r4_12,trans98_r4_13,trans98_r4_14,trans98_r4_15]
noncomputable def trans98_r5_0 : Fin 16 → CBox := ![⟨⟨(-4447237770943575990914),(-4447234904714984982258)⟩,⟨(-9164787256046116682257),(-9164784389817525673604)⟩⟩,⟨⟨(-4462997703989507356713),(-4462994843328009987247)⟩,⟨(-9122454589336173750832),(-9122451728674676381370)⟩⟩,⟨⟨(-4493963983518206778845),(-4493961133964415506510)⟩,⟨(-9038030265446472266676),(-9038027415892680994345)⟩⟩,⟨⟨(-4539041940920505859498),(-4539039107952404142436)⟩,⟨(-8912001428329790245198),(-8911998595361688528141)⟩⟩,⟨⟨(-4596620674264581355053),(-4596617863267020465744)⟩,⟨(-8745111212048239008708),(-8745108401050678119402)⟩⟩,⟨⟨(-4664609913818066678646),(-4664607130052895074230)⟩,⟨(-8538372554991321484080),(-8538369771226149879667)⟩⟩,⟨⟨(-4740488396990825165668),(-4740485645568412158157)⟩,⟨(-8293084853639175757769),(-8293082102216762750261)⟩⟩,⟨⟨(-4821363048068356981618),(-4821360333919976892661)⟩,⟨(-8010852036578106717641),(-8010849322429726628687)⟩⟩,⟨⟨(-4904038041313037395272),(-4904035369165697051129)⟩,⟨(-7693600399452351557732),(-7693597727305011213592)⟩⟩,⟨⟨(-4985092590197771946205),(-4985089964549445798259)⟩,⟨(-7343594374238297718558),(-7343591748589971570616)⟩⟩,⟨⟨(-5060966054305844325830),(-5060963479403784848237)⟩,⟨(-6963448322144682809933),(-6963445747242623332343)⟩⟩,⟨⟨(-5128048695767181866928),(-5128046175371502215408)⟩,⟨(-6556132446753873007899),(-6556129926358193356383)⟩⟩,⟨⟨(-5182776158151870212701),(-5182773695944874865258)⟩,⟨(-6124971026919941567086),(-6124968564712946219645)⟩⟩,⟨⟨(-5221725498387405049558),(-5221723097749046557297)⟩,⟨(-5673631372014994719590),(-5673628971376636227332)⟩⟩,⟨⟨(-5241710385623988577156),(-5241708049624208891539)⟩,⟨(-5206102196945751402035),(-5206099860945971716421)⟩⟩,⟨⟨(-5239872914097080128897),(-5239870645480198792113)⟩,⟨(-4726660501655366013712),(-4726658233038484676932)⟩⟩]
noncomputable def trans98_r5_1 : Fin 16 → CBox := ![⟨⟨(-5213769370938643311640),(-5213767172123416458741)⟩,⟨(-4239826502221919624629),(-4239824303406692771733)⟩⟩,⟨⟨(-5161447273932381486675),(-5161445146997650916854)⟩,⟨(-3750306685287434807572),(-3750304558352704237753)⟩⟩,⟨⟨(-5081511061663055651365),(-5081509008356948525331)⟩,⟨(-3262925623049265319447),(-3262923569743158193415)⟩⟩,⟨⟨(-4973173990742421795231),(-4973172012470402721320)⟩,⟨(-2782547768585960801597),(-2782545790313941727687)⟩⟩,⟨⟨(-4836294078030013674587),(-4836292175872053194901)⟩,⟨(-2313991023348978416554),(-2313989121191017936869)⟩⟩,⟨⟨(-4671392321339059149998),(-4671390496036998679888)⟩,⟨(-1861934401433051093619),(-1861932576130990623510)⟩⟩,⟨⟨(-4479651934244002261906),(-4479650186229996000274)⟩,⟨(-1430822578629829450152),(-1430820830615823188521)⟩⟩,⟨⟨(-4262897927597028321525),(-4262896256975132292648)⟩,⟨(-1024770480106637173770),(-1024768809484741144894)⟩⟩,⟨⟨(-4023557042610663369572),(-4023555449199303180819)⟩,⟨(-647471302379362077801),(-647469708968001889049)⟩⟩,⟨⟨(-3764598763138555963303),(-3764597246460847076744)⟩,⟨(-302111462445584522444),(-302109945767875635885)⟩⟩,⟨⟨(-3489458876331055229615),(-3489457435654055598498)⟩,⟨8704096409886356707,8705537086885987825⟩⟩,⟨⟨(-3201947776950133666146),(-3201946411271195022943)⟩,⟨283013043115414698284,283014408794353341488⟩⟩,⟨⟨(-2906146383101091462143),(-2906145091197914695204)⟩,⟨519540439727131612964,519541731630308379904⟩⟩,⟨⟨(-2606293113364161397994),(-2606291893735788288288)⟩,⟨717724914990187093769,717726134618560203475⟩⟩,⟨⟨(-2306665830954149386205),(-2306664681871635736057)⟩,⟨877724668700026964582,877725817782540614732⟩⟩,⟨⟨(-2011462960223740537637),(-2011461879858147351057)⟩,⟨1000402538276131541118,1000403618641724727699⟩⟩]
noncomputable def trans98_r5_2 : Fin 16 → CBox := ![⟨⟨(-1724688099863453945874),(-1724687086247984192510)⟩,⟨1087290221607322860908,1087291235222792614273⟩⟩,⟨⟨(-1450042380841602327033),(-1450041431843638308464)⟩,⟨1140532639320074012823,1140533588318038031393⟩⟩,⟨⟨(-1190828542065465902764),(-1190827655455055911991)⟩,⟨1162814287802905844212,1162815174413315834985⟩⟩,⟨⟨(-949870229308745972662),(-949869402735902949543)⟩,⟨1157270234977854112356,1157271061550697135475⟩⟩,⟨⟨(-729449381546028924477),(-729448612598284976936)⟩,⟨1127385098971680663878,1127385867919424611420⟩⟩,⟨⟨(-531263784116007871892),(-531263070258957892299)⟩,⟨1076883884314649370451,1076884598171699350045⟩⟩,⟨⟨(-356405977650461403538),(-356405316376705349703)⟩,⟨1009618900385432673625,1009619561659188727460⟩⟩,⟨⟨(-205363763692091437910),(-205363152444677456857)⟩,⟨929457128724266266195,929457739971680247248⟩⟩,⟨⟨(-78041590730249042376),(-78041026968003896099)⟩,⟨840172332178253823373,840172895940498969650⟩⟩,⟨⟨26198806911256523362,26199325768556164937⟩,⟨745345909801533341229,745346428658832982803⟩⟩,⟨⟨108480963030883733916,108481439501326508970⟩,⟨648280015938141439247,648280492408584214301⟩⟩,⟨⟨170342549962688965408,170342986553482189449⟩,⟨551925805825162106236,551926242415955330277⟩⟩,⟨⟨213654192915709725629,213654592070276491849⟩,⟨458828884357815761394,458829283512382527614⟩⟩,⟨⟨240532158118048538025,240532522244613539175⟩,⟨371093163714027883173,371093527840592884323⟩⟩,⟨⟨253248935053267206874,253249266474212072957⟩,⟨290363432618588598019,290363764039533464101⟩⟩,⟨⟨254145610762377413437,254145911745777829022⟩,⟨217826056036784586204,217826357020185001788⟩⟩]
noncomputable def trans98_r5_3 : Fin 16 → CBox := ![⟨⟨245549614668697681081,245549887380766195321⟩,⟨154226410578958567992,154226683291027082232⟩⟩,⟨⟨229700920557909119989,229701167103547557590⟩,⟨99900960985980667505,99901207531619105105⟩⟩,⟨⟨208689165729755815442,208689388102609395160⟩,⟨54821333802873129588,54821556175726709305⟩⟩,⟨⟨184403428036345691416,184403628154068718377⟩,⟨18647369210069633052,18647569327792660013⟩⟩,⟨⟨158495638376698377682,158495818042458328251⟩,⟨(-9214055110290269105),(-9213875444530318536)⟩⟩,⟨⟨132357845876266592115,132358006815309728057⟩,⟨(-29547634764059077008),(-29547473825015941066)⟩⟩,⟨⟨107112841904740257454,107112985727173690379⟩,⟨(-43268715841858582570),(-43268572019425149645)⟩⟩,⟨⟨83617025345850348334,83617153578086159839⟩,⟨(-51365544039380960861),(-51365415807145149357)⟩⟩,⟨⟨62473887249648197369,62474001306055666743⟩,⟨(-54846943989735912716),(-54846829933328443342)⟩⟩,⟨⟨44056127951923212410,44056229167533951787⟩,⟨(-54697157201477016878),(-54697055985866277501)⟩⟩,⟨⟨28534204976812828681,28534294606328142944⟩,⟨(-51838993307508636725),(-51838903677993322461)⟩⟩,⟨⟨15909043738817196793,15909123104331759076⟩,⟨(-47105872360048831290),(-47105792994534269007)⟩⟩,⟨⟨6046715731117736668,6046785837062495898⟩,⟨(-41222790697827715411),(-41222720591882956181)⟩⟩,⟨⟨(-1286921368464574134),(-1286859583404807852)⟩,⟨(-34795762959765258808),(-34795701174705492526)⟩⟩,⟨⟨(-6393340552545657686),(-6393286233769672886)⟩,⟨(-28308896272907055212),(-28308841954131070413)⟩⟩,⟨⟨(-9611590633651902681),(-9611542989432734960)⟩,⟨(-22127961437717135337),(-22127913793497967617)⟩⟩]
noncomputable def trans98_r5_4 : Fin 16 → CBox := ![⟨⟨(-11292656967461309371),(-11292615281667372643)⟩,⟨(-16509140334743355139),(-16509098648949418411)⟩⟩,⟨⟨(-11778537232762294830),(-11778500844213905152)⟩,⟨(-11611550363701413612),(-11611513975153023933)⟩⟩,⟨⟨(-11386264792120863781),(-11386233106743385808)⟩,⟨(-7512164905779118743),(-7512133220401640771)⟩⟩,⟨⟨(-10396787934098334561),(-10396760408399856095)⟩,⟨(-4221849421489993446),(-4221821895791514979)⟩⟩,⟨⟨(-9048346682828228970),(-9048322831243748523)⟩,⟨(-1701396647797018237),(-1701372796212537790)⟩⟩,⟨⟨(-7533789446091301473),(-7533768826067099363)⟩,⟨123348733229871527,123369353254073637⟩⟩,⟨⟨(-6001142095134955955),(-6001124313849805547)⟩,⟨1347956808507018536,1347974589792168943⟩⟩,⟨⟨(-4556679942278215085),(-4556664644807509670)⟩,⟨2077919620764510925,2077934918235216339⟩⟩,⟨⟨(-3269751050051419421),(-3269737923101115946)⟩,⟨2419429975579992684,2419443102530296159⟩⟩,⟨⟨(-2178647267758653013),(-2178636029435754130)⟩,⟨2472471379995703338,2472482618318602221⟩⟩,⟨⟨(-1296904681630771380),(-1296895084496364424)⟩,⟨2326102261685516812,2326111858819923769⟩⟩,⟨⟨(-619524964322569514),(-619516787794371873)⟩,⟨2055700833985349508,2055709010513547150⟩⟩,⟨⟨(-128730623971578698),(-128723675995526396)⟩,⟨1721860712838897830,1721867660814950132⟩⟩,⟨⟨201010591653812929,201016482566203885⟩,⟨1370588973843549950,1370594864755940906⟩⟩,⟨⟨398843147678821713,398848129615997762⟩,⟨1034452988229110566,1034457970166286615⟩⟩,⟨⟨494315332442671776,494319535766693251⟩,⟨734343396873327228,734347600197348702⟩⟩]
noncomputable def trans98_r5_5 : Fin 16 → CBox := ![⟨⟨515077926046734059,515081463018000739⟩,⟨481560828559426794,481564365530693474⟩⟩,⟨⟨485404347909554852,485407317519435505⟩,⟨279985996984985452,279988966594866105⟩⟩,⟨⟨425408969014016915,425411456407467341⟩,⟨128150045381752218,128152532775202644⟩⟩,⟨⟨350821284355949134,350823362955862621⟩,⟨21078702045519824,21080780645433312⟩⟩,⟨⟨273170468921390181,273172201264145362⟩,⟨(-48164296804122107),(-48162564461366926)⟩⟩,⟨⟨200243810649906437,200245251161986298⟩,⟨(-87264974398485287),(-87263533886405426)⟩⟩,⟨⟨136699893286334892,136701087962220648⟩,⟨(-103773811201896283),(-103772616526010527)⟩⟩,⟨⟨84739585900190806,84740574394012000⟩,⟨(-104518227312868172),(-104517238819046978)⟩⟩,⟨⟨44761822061434492,44762637741963452⟩,⟨(-95268101175255938),(-95267285494726978)⟩⟩,⟨⟨15954316083633400,15954988065375451⟩,⟨(-80602115264091352),(-80601443282349300)⟩⟩,⟨⟨(-3209961259663576),(-3209409049982469)⟩,⟨(-63921780758951540),(-63921228549270433)⟩⟩,⟨⟨(-14582656123457216),(-14582203377221105)⟩,⟨(-47563873806171876),(-47563421059935765)⟩⟩,⟨⟨(-20055333210579961),(-20054963015726529)⟩,⟨(-32968979592175417),(-32968609397321985)⟩⟩,⟨⟨(-21370309729512450),(-21370007699345212)⟩,⟨(-20872412661525377),(-20872110631358139)⟩⟩,⟨⟨(-20011792992242115),(-20011547229702767)⟩,⟨(-11492699292811842),(-11492453530272494)⟩⟩,⟨⟨(-17159813165127091),(-17159613600230365)⟩,⟨(-4701174953938227),(-4700975389041501)⟩⟩]
noncomputable def trans98_r5_6 : Fin 16 → CBox := ![⟨⟨(-13689486283731965),(-13689324668562104)⟩,⟨(-163454581472324),(-163292966302463)⟩⟩,⟨⟨(-10199797552372467),(-10199666949494795)⟩,⟨2550726088426255,2550856691303926⟩⟩,⟨⟨(-7058691596690524),(-7058586330008834)⟩,⟨3888613606632655,3888718873314345⟩⟩,⟨⟨(-4454254531516968),(-4454169871082790)⟩,⟨4263064928919600,4263149589353778⟩⟩,⟨⟨(-2444747072014944),(-2444679167445293)⟩,⟨4023799154673054,4023867059242706⟩⟩,⟨⟨(-1002920054092773),(-1002865703303756)⟩,⟨3445872095203182,3445926445992200⟩⟩,⟨⟨(-52245933210184),(-52202544933853)⟩,⟨2730182757265547,2730226145541878⟩⟩,⟨⟨505627638398568,505662201708953⟩,⟨2011477453352135,2011512016662520⟩⟩,⟨⟨771744499378961,771771995645259⟩,⟨1370204016946720,1370231513213018⟩⟩,⟨⟨837875224633174,837897065241642⟩,⟨845513312424289,845535153032756⟩⟩,⟨⟨780245944836858,780263248240960⟩,⟨447590682454380,447607985858483⟩⟩,⟨⟨657435725252754,657449406050608⟩,⟨168253792740565,168267473538419⟩⟩,⟨⟨511048369151320,511059157245981⟩,⟨(-10657366134244),(-10646578039584)⟩⟩,⟨⟨367996655105451,368005145929183⟩,⟨(-111151729451530),(-111143238627798)⟩⟩,⟨⟨243508705247666,243515371115694⟩,⟨(-155004326037563),(-154997660169534)⟩⟩,⟨⟨144232495380020,144237718726733⟩,⟨(-161361204102408),(-161355980755694)⟩⟩]
noncomputable def trans98_r5_7 : Fin 16 → CBox := ![⟨⟨71048440389871,71052522677582⟩,⟨(-145625435849848),(-145621353562138)⟩⟩,⟨⟨21387188760765,21390373856741⟩,⟨(-119233579219947),(-119230394123971)⟩⟩,⟨⟨(-9012841536933),(-9010362109654)⟩,⟨(-89985944461754),(-89983465034476)⟩⟩,⟨⟨(-24882852619032),(-24880926053698)⟩,⟨(-62665431936551),(-62663505371216)⟩⟩,⟨⟨(-30658654997613),(-30657161753069)⟩,⟨(-39753401568197),(-39751908323653)⟩⟩,⟨⟨(-30073773355035),(-30072617902573)⟩,⟨(-22117707030451),(-22116551577989)⟩⟩,⟨⟨(-26009604677009),(-26008712746827)⟩,⟨(-9602522273611),(-9601630343429)⟩⟩,⟨⟨(-20512647718881),(-20511960384669)⟩,⟨(-1490380333103),(-1489692998892)⟩⟩,⟨⟨(-14906117124053),(-14905588349186)⟩,⟨3165506730378,3166035505245⟩⟩,⟨⟨(-9942228823298),(-9941822533315)⟩,⟨5324039441454,5324445731437⟩⟩,⟨⟨(-5959076066988),(-5958764610170)⟩,⟨5831624261960,5831935718779⟩⟩,⟨⟨(-3020729057968),(-3020490671361)⟩,⟨5365795732428,5366034119035⟩⟩,⟨⟨(-1030363143167),(-1030181114189)⟩,⟨4424626004520,4424808033497⟩⟩,⟨⟨186047615169,186186430087⟩,⟨3343376845245,3343515660163⟩⟩,⟨⟨823183969746,823289598115⟩,⟨2324417764968,2324523393338⟩⟩,⟨⟨1062254332716,1062334595642⟩,⟨1470804993551,1470885256477⟩⟩]
noncomputable def trans98_r5_8 : Fin 16 → CBox := ![⟨⟨1053770207791,1053831061392⟩,⟨817631336157,817692189758⟩⟩,⟨⟨911958484593,912004593774⟩,⟨358114915691,358161024873⟩⟩,⟨⟨716364484672,716399349220⟩,⟨63403490415,63438354963⟩⟩,⟨⟨517232293070,517258622829⟩,⟨(-103667147322),(-103640817563)⟩⟩,⟨⟨342272889036,342292731236⟩,⟨(-179942608878),(-179922766678)⟩⟩,⟨⟨203312788622,203327726625⟩,⟨(-197270162101),(-197255224098)⟩⟩,⟨⟨102005880840,102017107789⟩,⟨(-180601282085),(-180590055136)⟩⟩,⟨⟨34280874223,34289304171⟩,⟨(-147867035968),(-147858606020)⟩⟩,⟨⟨(-6488502544),(-6482185661)⟩,⟨(-110837538435),(-110831221553)⟩⟩,⟨⟨(-27428540833),(-27423810986)⟩,⟨(-76403306051),(-76398576205)⟩⟩,⟨⟨(-34989004436),(-34985468542)⟩,⟨(-47915359412),(-47911823518)⟩⟩,⟨⟨(-34399024190),(-34396383045)⟩,⟨(-26378642504),(-26376001359)⟩⟩,⟨⟨(-29537236284),(-29535267087)⟩,⟨(-11406778537),(-11404809340)⟩⟩,⟨⟨(-23042536316),(-23041068828)⟩,⟨(-1920431118),(-1918963630)⟩⟩,⟨⟨(-16539310122),(-16538218285)⟩,⟨3385871053,3386962889⟩⟩,⟨⟨(-10893815948),(-10893004056)⟩,⟨5763825682,5764637574⟩⟩]
noncomputable def trans98_r5_9 : Fin 16 → CBox := ![⟨⟨(-6452719622),(-6452116938)⟩,⟨6269183620,6269786304⟩⟩,⟨⟨(-3239956495),(-3239509234)⟩,⟨5712301842,5712749104⟩⟩,⟨⟨(-1104809060),(-1104477609)⟩,⟨4664809583,4665141034⟩⟩,⟨⟨175965462,176210998⟩,⟨3495229519,3495475055⟩⟩,⟨⟨834218855,834400473⟩,⟨2415171446,2415353064⟩⟩,⟨⟨1075396127,1075530453⟩,⟨1524887096,1525021422⟩⟩,⟨⟨1063557504,1063656732⟩,⟨852331306,852430533⟩⟩,⟨⟨919017556,919090846⟩,⟨383509490,383582780⟩⟩,⟨⟨722966275,723020334⟩,⟨84125870,84179929⟩⟩,⟨⟨525147266,525187150⟩,⟨(-86278962),(-86239078)⟩⟩,⟨⟨352111162,352140559⟩,⟨(-166052585),(-166023188)⟩⟩,⟨⟨214659225,214680893⟩,⟨(-187354966),(-187333298)⟩⟩,⟨⟨113860255,113876211⟩,⟨(-174838031),(-174822076)⟩⟩,⟨⟨45509843,45521599⟩,⟨(-145949814),(-145938058)⟩⟩,⟨⟨3174644,3183298⟩,⟨(-112050095),(-112041441)⟩⟩,⟨⟨(-19912722),(-19906317)⟩,⟨(-79802480),(-79796074)⟩⟩]
noncomputable def trans98_r5_10 : Fin 16 → CBox := ![⟨⟨(-29813802),(-29809063)⟩,⟨(-52525342),(-52520603)⟩⟩,⟨⟨(-31430919),(-31427408)⟩,⟨(-31341658),(-31338147)⟩⟩,⟨⟨(-28420827),(-28418229)⟩,⟨(-16070705),(-16068107)⟩⟩,⟨⟨(-23312015),(-23310089)⟩,⟨(-5866806),(-5864880)⟩⟩,⟨⟨(-17713043),(-17711617)⟩,⟨358582,360008⟩⟩,⟨⟨(-12541193),(-12540135)⟩,⟨3683556,3684613⟩⟩,⟨⟨(-8231779),(-8230995)⟩,⟨5043946,5044731⟩⟩,⟨⟨(-4910090),(-4909508)⟩,⟨5182221,5182804⟩⟩,⟨⟨(-2521440),(-2521007)⟩,⟨4645279,4645712⟩⟩,⟨⟨(-922514),(-922192)⟩,⟨3808121,3808443⟩⟩,⟨⟨59305,59545⟩,⟨2908023,2908264⟩⟩,⟨⟨590969,591149⟩,⟨2079850,2080031⟩⟩,⟨⟨816013,816149⟩,⟨1387473,1387608⟩⟩,⟨⟨848071,848173⟩,⟨849170,849272⟩⟩,⟨⟨771132,771209⟩,⟨456680,456757⟩⟩,⟨⟨643296,643355⟩,⟨188537,188596⟩⟩]
noncomputable def trans98_r5_11 : Fin 16 → CBox := ![⟨⟨501916,501960⟩,⟨18750,18794⟩⟩,⟨⟨368814,368849⟩,⟨(-78051),(-78016)⟩⟩,⟨⟨254930,254957⟩,⟨(-123941),(-123914)⟩⟩,⟨⟨164070,164092⟩,⟨(-136674),(-136652)⟩⟩,⟨⟨95762,95779⟩,⟨(-129640),(-129623)⟩⟩,⟨⟨47267,47280⟩,⟨(-112353),(-112339)⟩⟩,⟨⟨14926,14938⟩,⟨(-91156),(-91144)⟩⟩,⟨⟨(-5011),(-5001)⟩,⟨(-69966),(-69957)⟩⟩,⟨⟨(-15936),(-15927)⟩,⟨(-50949),(-50940)⟩⟩,⟨⟨(-20674),(-20666)⟩,⟨(-35077),(-35069)⟩⟩,⟨⟨(-21437),(-21431)⟩,⟨(-22566),(-22559)⟩⟩,⟨⟨(-19868),(-19862)⟩,⟨(-13191),(-13185)⟩⟩,⟨⟨(-17120),(-17114)⟩,⟨(-6513),(-6507)⟩⟩,⟨⟨(-13957),(-13952)⟩,⟨(-2014),(-2009)⟩⟩,⟨⟨(-10853),(-10849)⟩,⟨810,815⟩⟩,⟨⟨(-8070),(-8065)⟩,⟨2407,2412⟩⟩]
noncomputable def trans98_r5_12 : Fin 16 → CBox := ![⟨⟨(-5725),(-5720)⟩,⟨3148,3152⟩⟩,⟨⟨(-3843),(-3839)⟩,⟨3324,3329⟩⟩,⟨⟨(-2398),(-2394)⟩,⟨3155,3159⟩⟩,⟨⟨(-1333),(-1328)⟩,⟨2797,2802⟩⟩,⟨⟨(-582),(-578)⟩,⟨2359,2363⟩⟩,⟨⟨(-80),(-76)⟩,⟨1908,1913⟩⟩,⟨⟨233,237⟩,⟨1488,1492⟩⟩,⟨⟨409,413⟩,⟨1118,1122⟩⟩,⟨⟨488,492⟩,⟨809,813⟩⟩,⟨⟨503,506⟩,⟨559,563⟩⟩,⟨⟨477,481⟩,⟨363,367⟩⟩,⟨⟨428,432⟩,⟨216,219⟩⟩,⟨⟨370,373⟩,⟨109,112⟩⟩,⟨⟨309,313⟩,⟨32,36⟩⟩,⟨⟨250,254⟩,⟨(-18),(-14)⟩⟩,⟨⟨198,201⟩,⟨(-50),(-46)⟩⟩]
noncomputable def trans98_r5_13 : Fin 16 → CBox := ![⟨⟨152,156⟩,⟨(-68),(-64)⟩⟩,⟨⟨113,117⟩,⟨(-76),(-72)⟩⟩,⟨⟨81,85⟩,⟨(-77),(-73)⟩⟩,⟨⟨56,60⟩,⟨(-74),(-70)⟩⟩,⟨⟨36,40⟩,⟨(-68),(-65)⟩⟩,⟨⟨20,24⟩,⟨(-61),(-57)⟩⟩,⟨⟨9,13⟩,⟨(-53),(-50)⟩⟩,⟨⟨1,5⟩,⟨(-46),(-42)⟩⟩,⟨⟨(-5),(-1)⟩,⟨(-39),(-35)⟩⟩,⟨⟨(-8),(-5)⟩,⟨(-32),(-29)⟩⟩,⟨⟨(-11),(-8)⟩,⟨(-26),(-23)⟩⟩,⟨⟨(-12),(-9)⟩,⟨(-21),(-18)⟩⟩,⟨⟨(-13),(-9)⟩,⟨(-17),(-14)⟩⟩,⟨⟨(-13),(-9)⟩,⟨(-13),(-10)⟩⟩,⟨⟨(-12),(-9)⟩,⟨(-11),(-7)⟩⟩,⟨⟨(-12),(-8)⟩,⟨(-8),(-5)⟩⟩]
noncomputable def trans98_r5_14 : Fin 16 → CBox := ![⟨⟨(-11),(-8)⟩,⟨(-6),(-3)⟩⟩,⟨⟨(-10),(-6)⟩,⟨(-5),(-1)⟩⟩,⟨⟨(-10),(-6)⟩,⟨(-4),0⟩⟩,⟨⟨(-9),(-5)⟩,⟨(-3),1⟩⟩,⟨⟨(-8),(-4)⟩,⟨(-2),2⟩⟩,⟨⟨(-7),(-3)⟩,⟨(-1),2⟩⟩,⟨⟨(-6),(-3)⟩,⟨(-1),2⟩⟩,⟨⟨(-6),(-3)⟩,⟨(-1),3⟩⟩,⟨⟨(-5),(-2)⟩,⟨0,3⟩⟩,⟨⟨(-5),(-1)⟩,⟨0,3⟩⟩,⟨⟨(-4),(-1)⟩,⟨0,3⟩⟩,⟨⟨(-4),(-1)⟩,⟨0,3⟩⟩,⟨⟨(-3),0⟩,⟨0,3⟩⟩,⟨⟨(-4),0⟩,⟨0,4⟩⟩,⟨⟨(-3),0⟩,⟨0,3⟩⟩,⟨⟨(-3),0⟩,⟨0,3⟩⟩]
noncomputable def trans98_r5_15 : Fin 16 → CBox := ![⟨⟨(-3),0⟩,⟨0,3⟩⟩,⟨⟨(-2),1⟩,⟨0,3⟩⟩,⟨⟨(-3),1⟩,⟨(-1),3⟩⟩,⟨⟨(-2),1⟩,⟨0,3⟩⟩,⟨⟨(-2),1⟩,⟨0,3⟩⟩,⟨⟨(-2),1⟩,⟨0,3⟩⟩,⟨⟨(-2),1⟩,⟨0,3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),1⟩,⟨(-1),3⟩⟩,⟨⟨(-2),1⟩,⟨(-1),3⟩⟩,⟨⟨(-2),1⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩,⟨⟨(-2),2⟩,⟨(-1),3⟩⟩]
noncomputable def trans98_r5 : Fin 16 → Fin 16 → CBox := ![trans98_r5_0,trans98_r5_1,trans98_r5_2,trans98_r5_3,trans98_r5_4,trans98_r5_5,trans98_r5_6,trans98_r5_7,trans98_r5_8,trans98_r5_9,trans98_r5_10,trans98_r5_11,trans98_r5_12,trans98_r5_13,trans98_r5_14,trans98_r5_15]
noncomputable def trans98 : Fin 6 → Fin 16 → Fin 16 → CBox := ![trans98_r0,trans98_r1,trans98_r2,trans98_r3,trans98_r4,trans98_r5]
noncomputable def trans99Expr (j : Fin 6) (i k : Fin 16) : CBox := (trans98 j i k).mul (transStep j i k)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual91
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

namespace SharpPlanar.Residual91
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨91,by norm_num [residues]⟩
end SharpPlanar.Residual91

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual93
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

namespace SharpPlanar.Residual93
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨93,by norm_num [residues]⟩
end SharpPlanar.Residual93

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual96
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

namespace SharpPlanar.Residual96
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨96,by norm_num [residues]⟩
end SharpPlanar.Residual96

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual97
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

namespace SharpPlanar.Residual97
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨97,by norm_num [residues]⟩
end SharpPlanar.Residual97

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual99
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

namespace SharpPlanar.Residual99
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def node : Node := ⟨99,by norm_num [residues]⟩
end SharpPlanar.Residual99

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_FullMomentBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open MeasureTheory
open scoped BigOperators
noncomputable def tableHJet (a : Bool) (ell : ℕ) (s : ℝ) : ℝ :=
  cardinalSeries (tableData a) ell s+K (tableData (!a)) ell s
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TailCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Tails of the interpolation coefficients

Truncating a summable coefficient family contracts its norm. The finite rational
table for OpenAI's sharp planar Fourier construction bounds the tails of the
exact coefficients through the coefficient error estimate.
-/

namespace SharpPlanar
open Numerical
open scoped BigOperators
noncomputable def tailList (x : X) (N : ℕ) : X :=
  ⟨(fun k => if N<k.1.val then x k else 0), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs,apply_ite,abs_zero]
      using tailScalar_summable_e x N⟩
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Envelopes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Spectral derivative bounds

Monotone spectral envelopes bound the cardinal functions and their Fourier kernels.
The estimates follow *A sharp Fourier certificate for planar circle packing*
(OpenAI, 2026).
-/

namespace SharpPlanar
open IntegerBasis
open scoped BigOperators
noncomputable def directEnvelope (ell : ℕ) : ℝ :=
  ∑ j : Fin 6,densityCap j/6*(Real.pi*((j.val:ℝ)+1)/6)^ell
noncomputable def transformEnvelope (ell : ℕ) (s : ℝ) : ℝ :=
  ∑ j : Fin 6,densityCap j*pieceL j s*(Real.pi*zCap ⟨j.val,by omega⟩)^ell
noncomputable def atomicEnvelope (ell : ℕ) (s : ℝ) : ℝ :=
  ∑ j : Fin 7,atomL j s*(Real.pi*zCap j)^ell
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_FourierPairSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local instance] OAI.circleMeasurableSpace OAI.circleBorelSpace

namespace OAI

open MeasureTheory ComplexConjugate
open scoped FourierTransform RealInnerProductSpace

open scoped FourierTransform RealInnerProductSpace

namespace SharpPlanar


noncomputable def gaussianCoeff (t : ℝ) : ℂ :=
  (Real.pi : ℂ) * b * ((h : ℂ) - Complex.I*t)

noncomputable def spectralGaussian (t : ℝ) (x : Plane) : ℂ :=
  Complex.exp (-gaussianCoeff t * (‖x‖ : ℂ)^2)

end SharpPlanar

namespace SharpPlanar

noncomputable def gaussianSpectral (μ : Measure ℝ) (f : ℝ → ℂ) (x : Plane) : ℂ :=
  ∫ t, spectralGaussian t x * f t ∂μ

noncomputable def qComplex (p : CardinalData) (x : Plane) : ℂ :=
  gaussianSpectral (Measure.dirac 0) (fun _ => (p.C : ℂ)*Pcoeff 0) x +
    (∑ j ∈ Finset.Icc (1 : ℕ) 6,
      gaussianSpectral (Measure.dirac ((j : ℝ)/6))
        (fun _ => 2*(p.C : ℂ)*Pcoeff j) x) +
    (∑ j ∈ Finset.range 6,
      gaussianSpectral (volume.restrict (Set.Icc ((j : ℝ)/6) (((j : ℝ)+1)/6)))
        (density p j) x)

end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_HexLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open scoped BigOperators
noncomputable def hexNode (v : ℤ×ℤ) (hv : v≠0) : Node := ⟨hexNat v,hexNat_pos_e hv,hexNat_residue_e v⟩
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_RationalBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Rational Fourier envelopes

Explicit rational majorants control the direct and transformed spectral envelopes
at integral and half-integral radii.
-/

namespace SharpPlanar
open IntegerBasis
open scoped BigOperators
noncomputable def pieceIntCap (j : Fin 6) (n : ℕ) : ℝ :=
  lambdaCap ⟨j.val,by omega⟩*pieceBase j^n*massRational j n
noncomputable def atomIntCap (j : Fin 7) (n : ℕ) : ℝ :=
  atomMass j*lambdaCap j*atomBase j^n
noncomputable def halfBase : Fin 6 → ℝ := ![21657/1000000,85318/1000000,243240/1000000,469014/1000000,703381/1000000,910487/1000000]
noncomputable def halfMass (j : Fin 6) : ℝ :=
  if slopeCap j=0 then 1/6 else min (1/6) (2/((314159/100000:ℝ)*slopeCap j))
noncomputable def halfCap (j : Fin 6) : ℝ := lambdaCap ⟨j.val,by omega⟩*halfBase j*halfMass j
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_TailHead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open scoped BigOperators
def shortNode : Fin 21 → Node := ![⟨1,by norm_num [residues]⟩,⟨3,by norm_num [residues]⟩,⟨4,by norm_num [residues]⟩,⟨7,by norm_num [residues]⟩,⟨9,by norm_num [residues]⟩,⟨12,by norm_num [residues]⟩,⟨13,by norm_num [residues]⟩,⟨15,by norm_num [residues]⟩,⟨16,by norm_num [residues]⟩,⟨19,by norm_num [residues]⟩,⟨21,by norm_num [residues]⟩,⟨24,by norm_num [residues]⟩,⟨25,by norm_num [residues]⟩,⟨27,by norm_num [residues]⟩,⟨28,by norm_num [residues]⟩,⟨31,by norm_num [residues]⟩,⟨33,by norm_num [residues]⟩,⟨36,by norm_num [residues]⟩,⟨37,by norm_num [residues]⟩,⟨39,by norm_num [residues]⟩,⟨40,by norm_num [residues]⟩]
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Theta
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open Complex
noncomputable def thetaKernel (a : ℂ) (r : ℝ) (k j : ℤ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*a*(((j:ℂ)+(k:ℂ)/2)^2/(r:ℂ)+(r:ℂ)*(k:ℂ)^2))

end SharpPlanar

end OAI
end


