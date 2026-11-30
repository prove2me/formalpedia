-- Prove2me | Definitions.hex_57.hex_86.Def_OAIQ098G1476
-- name    : OAIQ098G1476
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T19:19:20.335068+00:00
-- url     : https://prove2.me/theorems/5786551a-14af-44d4-8f09-a2b2184f5256
-- title:
--   Definitions bundle OAIQ098G1476 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.CachedData.mpower1_16Expr`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_MomentPowers20`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers20.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G020` and `OAIQ098G447` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.Bernstein0.N1_right.t16_contains_g`, `OAI.SharpPlanar.Bernstein0.N1_right.t17_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t15_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t16_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t14_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t15_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t14_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t15_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_left.t14_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_left.t15_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_left.t16_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_right.t14_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_right.t15_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_right.t16_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_left.t14_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_left.t15_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_left.t16_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_right.t14_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_right.t15_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_right.t16_contains_g`, `OAI.SharpPlanar.CachedData.hk0_1_19_contains_g`, `OAI.SharpPlanar.CachedData.hk1_1_19_contains_g`, `OAI.SharpPlanar.CachedData.hm0_0_1_18.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_1_18.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_1_18.realContains_g`, `OAI.SharpPlanar.CachedData.hm4_0_1_19.realContains_g`, `OAI.SharpPlanar.CachedData.hm4_1_1_19.realContains_g` and `OAI.SharpPlanar.CachedData.mpower1_20_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_4e.hex_fe.Def_OAIQ098G020
import Definitions.hex_e8.hex_fe.Def_OAIQ098G447

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_MomentPowers20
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
noncomputable def mpower1_16Expr (j : Fin 6) (i k : Fin 16) : CBox := ((mpower1_15 j i k).mul (piI.mul (gridRows j i k).z)).scale 1 16
end SharpPlanar.CachedData

end OAI
end


