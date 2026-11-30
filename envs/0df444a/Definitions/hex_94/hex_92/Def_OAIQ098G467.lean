-- Prove2me | Definitions.hex_94.hex_92.Def_OAIQ098G467
-- name    : OAIQ098G467
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:46:40.811731+00:00
-- url     : https://prove2.me/theorems/9492339a-90e5-4ce3-9907-6bb91aeaa98e
-- title:
--   Definitions bundle OAIQ098G467 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.mpower1_3`, `OAI.SharpPlanar.CachedData.mpower1_3_r1`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_MomentPowers5`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G462` and `OAIQ098G466` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1488`, `OAIQ098G468`, `OAIQ098G490`, `OAIQ098G507`, `OAIQ098G537`, `OAIQ098G570`, `OAIQ098G587`, `OAIQ098G611`, `OAIQ098G618`, `OAIQ098G659`, `OAIQ098G674`, `OAIQ098G697`, `OAIQ098G717` and `OAIQ098G737`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_0c.hex_d5.Def_OAIQ098G462
import Definitions.hex_16.hex_c4.Def_OAIQ098G466

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_MomentPowers5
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
noncomputable def mpower1_3_r1 : Fin 16 → Fin 16 → CBox := ![mpower1_3_r1_0,mpower1_3_r1_1,mpower1_3_r1_2,mpower1_3_r1_3,mpower1_3_r1_4,mpower1_3_r1_5,mpower1_3_r1_6,mpower1_3_r1_7,mpower1_3_r1_8,mpower1_3_r1_9,mpower1_3_r1_10,mpower1_3_r1_11,mpower1_3_r1_12,mpower1_3_r1_13,mpower1_3_r1_14,mpower1_3_r1_15]
noncomputable def mpower1_3 : Fin 6 → Fin 16 → Fin 16 → CBox := ![mpower1_3_r0,mpower1_3_r1,mpower1_3_r2,mpower1_3_r3,mpower1_3_r4,mpower1_3_r5]
end SharpPlanar.CachedData

end OAI
end


