-- Prove2me | Definitions.hex_35.hex_c9.Def_OAIQ098G1684
-- name    : OAIQ098G1684
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:36:39.536777+00:00
-- url     : https://prove2.me/theorems/35c95479-b57c-44d2-9c93-182f2d2b27e5
-- title:
--   Definitions bundle OAIQ098G1684 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.headNodeNat`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_TailHead`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/TailHead.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G1643` and `OAIQ098G1646` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1685` and `OAIQ098G1686`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_a8.hex_06.Def_OAIQ098G1643
import Definitions.hex_88.hex_70.Def_OAIQ098G1646

section
-- module Solutions.OAIQ098_PP.PlanarPacking_TailHead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open scoped BigOperators
def headNodeNat : HeadNodeIndex → ℕ
  | none => 0
  | some i => (shortNode i).val
end SharpPlanar

end OAI
end


