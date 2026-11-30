-- Prove2me | Definitions.hex_4e.hex_99.Def_OAIQ098G1661
-- name    : OAIQ098G1661
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T20:50:27.146927+00:00
-- url     : https://prove2.me/theorems/4e995c80-f037-44b3-82f0-5fa26d79689c
-- title:
--   Definitions bundle OAIQ098G1661 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.Residual100.box1_1`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_Residual100`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Residual100.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G100`, `OAIQ098G1392` and `OAIQ098G1456` of this split.
--
--   **Imported by** (directly, in this split): the proof of `OAI.SharpPlanar.Residual100.bound1_1_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_df.hex_c1.Def_OAIQ098G100
import Definitions.hex_bb.hex_82.Def_OAIQ098G1392
import Definitions.hex_8d.hex_ef.Def_OAIQ098G1456

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual100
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

namespace SharpPlanar.Residual100
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def box1_1 : RBox := (RBox.rat (-2) 10000000000).add ((tm0_100_1.realAnswer.add (((dBox 100).mul tm0_100_0.realAnswer).neg)).mul (qiBox 100))
end SharpPlanar.Residual100

end OAI
end


