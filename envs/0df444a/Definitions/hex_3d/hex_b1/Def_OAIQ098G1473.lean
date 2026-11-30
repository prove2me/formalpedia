-- Prove2me | Definitions.hex_3d.hex_b1.Def_OAIQ098G1473
-- name    : OAIQ098G1473
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T19:19:02.917801+00:00
-- url     : https://prove2.me/theorems/3db14137-607d-477a-845a-9aa888eed007
-- title:
--   Definitions bundle OAIQ098G1473 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.mpower1_11Expr`, `OAI.SharpPlanar.CachedData.mpower1_12Expr`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_MomentPowers15`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers15.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G020` and `OAIQ098G440` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.Bernstein0.N1_right.t11_contains_g`, `OAI.SharpPlanar.Bernstein12.N0_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein12.N0_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein12.N1_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein12.N1_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein13.N0_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein13.N0_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein13.N1_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein13.N1_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_left.t10_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_left.t11_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_right.t10_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_right.t11_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_left.t10_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_left.t11_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_right.t10_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_right.t11_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t10_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein21.N1_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein21.N1_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein24.N0_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein24.N0_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein24.N1_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein24.N1_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein3.N0_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein3.N0_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein3.N1_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein3.N1_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_left.t10_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_right.t10_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t10_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_right.t10_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_right.t9_contains_g`, `OAI.SharpPlanar.CachedData.hk16_1_13_contains_g`, `OAI.SharpPlanar.CachedData.hk3_1_12_contains_g`, `OAI.SharpPlanar.CachedData.hk9_1_13_contains_g`, `OAI.SharpPlanar.CachedData.hm0_0_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm0_0_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm12_0_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm12_0_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm12_1_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm12_1_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm13_0_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm13_1_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_0_1_11.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_0_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_1_1_11.realContains_g`, `OAI.SharpPlanar.CachedData.hm15_1_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm16_0_1_11.realContains_g`, `OAI.SharpPlanar.CachedData.hm16_0_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm16_1_1_11.realContains_g`, `OAI.SharpPlanar.CachedData.hm16_1_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm3_0_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm3_1_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm4_0_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm4_0_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm4_1_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm4_1_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_0_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_1_1_13.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_0_1_11.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_0_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_1_1_11.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_1_1_12.realContains_g` and `OAI.SharpPlanar.CachedData.mpower1_14_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_4e.hex_fe.Def_OAIQ098G020
import Definitions.hex_af.hex_a9.Def_OAIQ098G440

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_MomentPowers15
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
noncomputable def mpower1_11Expr (j : Fin 6) (i k : Fin 16) : CBox := ((mpower1_10 j i k).mul (piI.mul (gridRows j i k).z)).scale 1 11
noncomputable def mpower1_12Expr (j : Fin 6) (i k : Fin 16) : CBox := ((mpower1_11 j i k).mul (piI.mul (gridRows j i k).z)).scale 1 12
end SharpPlanar.CachedData

end OAI
end


