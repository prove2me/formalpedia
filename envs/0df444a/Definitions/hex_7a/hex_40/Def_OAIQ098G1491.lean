-- Prove2me | Definitions.hex_7a.hex_40.Def_OAIQ098G1491
-- name    : OAIQ098G1491
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T19:22:53.831798+00:00
-- url     : https://prove2.me/theorems/7a406ddc-93ee-424a-aeed-fe72b27b5d7c
-- title:
--   Definitions bundle OAIQ098G1491 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.mpower1_7Expr`, `OAI.SharpPlanar.CachedData.mpower1_8Expr`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_MomentPowers10`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G020` and `OAIQ098G470` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.Bernstein0.N1_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein0.N1_right.t8_contains_g`, `OAI.SharpPlanar.Bernstein12.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein12.N0_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein12.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein12.N0_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein12.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein12.N1_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein12.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein12.N1_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein13.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein13.N0_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein13.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein13.N0_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein13.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein13.N1_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein13.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein13.N1_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein15.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein15.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein15.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein15.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein21.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein21.N1_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein21.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein21.N1_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein24.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein24.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein24.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein24.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein28.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein28.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein28.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein28.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein31.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein31.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein31.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein31.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein3.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein3.N0_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein3.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein3.N0_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein3.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein3.N1_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein3.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein3.N1_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_right.t6_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_right.t5_contains_g`, `OAI.SharpPlanar.CachedData.hk16_1_8_contains_g`, `OAI.SharpPlanar.CachedData.hk9_1_8_contains_g`, `OAI.SharpPlanar.CachedData.hm15_0_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_1_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm16_0_1_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm16_1_1_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm24_0_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm24_1_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm25_0_1_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm25_0_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm25_1_1_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm25_1_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm28_0_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm28_1_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm33_0_1_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm33_1_1_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_0_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_1_1_8.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_0_1_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_1_1_7.realContains_g` and `OAI.SharpPlanar.CachedData.mpower1_9_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_4e.hex_fe.Def_OAIQ098G020
import Definitions.hex_ef.hex_48.Def_OAIQ098G470

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_MomentPowers10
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
noncomputable def mpower1_7Expr (j : Fin 6) (i k : Fin 16) : CBox := ((mpower1_6 j i k).mul (piI.mul (gridRows j i k).z)).scale 1 7
noncomputable def mpower1_8Expr (j : Fin 6) (i k : Fin 16) : CBox := ((mpower1_7 j i k).mul (piI.mul (gridRows j i k).z)).scale 1 8
end SharpPlanar.CachedData

end OAI
end


