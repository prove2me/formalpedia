-- Prove2me | Definitions.hex_bf.hex_70.Def_OAIQ098E014
-- name    : OAIQ098E014
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-04T05:24:30.372584+00:00
-- url     : https://prove2.me/theorems/bf7042ef-3906-4459-b702-3f7f5b344bdf
-- title:
--   Definitions bundle OAIQ098E014 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.scaleFactor`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Dilation`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Dilation.lean).
--
--   **Imports.** It imports the bundle `OAIQ098E001` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ098E240`; the statement `OAI.SharpPlanar.scaleFactor_pos_e`; the proof of `OAI.SharpPlanar.scaleFactor_pos_e`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_9d.hex_f0.Def_OAIQ098E001

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Dilation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open MeasureTheory
open scoped FourierTransform
noncomputable def scaleFactor : ℝ := (Real.sqrt b)⁻¹
end SharpPlanar

end OAI
end


