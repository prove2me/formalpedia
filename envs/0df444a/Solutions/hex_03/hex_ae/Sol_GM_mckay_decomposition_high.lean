-- Prove2me | solution 1 for GM.mckay_decomposition_high
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-30T09:13:24.843039+00:00
-- url     : https://prove2.me/submissions/95fd33cd-08e9-4faf-9793-935cdf458e58

import Mathlib
import Definitions.hex_ec.hex_a5.Def_GM

theorem solution :
    GM.jCoeff 3 = 2 * 1 + 2 * 196883 + 21296876 + 842609326
    ∧ GM.jCoeff 4 = 3 * 1 + 3 * 196883 + 21296876 + 2 * 842609326 + 18538750076
    ∧ GM.jCoeff 4 = 2 * 1 + 3 * 196883 + 2 * 21296876 + 842609326 + 19360062527
    ∧ GM.jCoeff 5 = 5 * 1 + 5 * 196883 + 2 * 21296876 + 3 * 842609326
        + 2 * 18538750076 + 293553734298
    ∧ GM.jCoeff 5 = 4 * 1 + 5 * 196883 + 3 * 21296876 + 2 * 842609326
        + 18538750076 + 19360062527 + 293553734298 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [GM.jCoeff]
