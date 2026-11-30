-- Prove2me | Definitions.hex_45.hex_8c.Def_OAIQ098G098
-- name    : OAIQ098G098
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:10:39.92904+00:00
-- url     : https://prove2.me/theorems/458cc968-fd5a-4648-b2ba-0f4b8a776b6c
-- title:
--   Definitions bundle OAIQ098G098 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.Numerical.dBase`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_NodeIntervals`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/NodeIntervals.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G059` and `OAIQ098G083` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ098G100`; the proof of `OAI.SharpPlanar.Numerical.qiBox_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_44.hex_7e.Def_OAIQ098G059
import Definitions.hex_15.hex_ea.Def_OAIQ098G083

section
-- module Solutions.OAIQ098_PP.PlanarPacking_NodeIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid
namespace Numerical

def dBase : RBox := (piBounds.mul bBounds).scale 7 9

end Numerical
end SharpPlanar

end OAI
end


