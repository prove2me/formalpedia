-- Prove2me | Definitions.hex_79.hex_14.Def_OAIQ098G073
-- name    : OAIQ098G073
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T19:01:56.894859+00:00
-- url     : https://prove2.me/theorems/7914a9c4-663b-463d-8204-f3190ee92d40
-- title:
--   Definitions bundle OAIQ098G073 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.IntegerIntervals.CBox.horner`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Intervals`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Intervals.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G047` and `OAIQ098G072` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ098G075`; the statement `OAI.SharpPlanar.IntegerIntervals.CBox.contains_horner_g`; the proof of `OAI.SharpPlanar.IntegerIntervals.CBox.contains_horner_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_e0.hex_09.Def_OAIQ098G047
import Definitions.hex_21.hex_2f.Def_OAIQ098G072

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

namespace SharpPlanar.IntegerIntervals

def CBox.horner (a : CBox) (k : ℕ) : ℕ → CBox
  | 0 => CBox.rat 1 (k.factorial:ℤ) 0 1
  | n+1 => (CBox.rat 1 (k.factorial:ℤ) 0 1).add (a.mul (a.horner (k+1) n))

end SharpPlanar.IntegerIntervals

end OAI
end


