-- Prove2me | Definitions.hex_be.hex_e1.Def_OAIQ098G1416
-- name    : OAIQ098G1416
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:21:26.93087+00:00
-- url     : https://prove2.me/theorems/bee1c956-338c-4eb2-b05c-a7b6ecfedd39
-- title:
--   Definitions bundle OAIQ098G1416 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.kernel28_1`, `OAI.SharpPlanar.CachedData.kernel28_1_r3`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_KernelValues30`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues30.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G1411` and `OAIQ098G1415` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1511` and `OAIQ098G1561`; the statement `OAI.SharpPlanar.CachedData.kernel28_1_contains_g`; the proof of `OAI.SharpPlanar.CachedData.kernel28_1_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_76.hex_71.Def_OAIQ098G1411
import Definitions.hex_7d.hex_b5.Def_OAIQ098G1415

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_KernelValues30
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
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
noncomputable def kernel28_1_r3 : Fin 16 → Fin 16 → CBox := ![kernel28_1_r3_0,kernel28_1_r3_1,kernel28_1_r3_2,kernel28_1_r3_3,kernel28_1_r3_4,kernel28_1_r3_5,kernel28_1_r3_6,kernel28_1_r3_7,kernel28_1_r3_8,kernel28_1_r3_9,kernel28_1_r3_10,kernel28_1_r3_11,kernel28_1_r3_12,kernel28_1_r3_13,kernel28_1_r3_14,kernel28_1_r3_15]
noncomputable def kernel28_1 : Fin 6 → Fin 16 → Fin 16 → CBox := ![kernel28_1_r0,kernel28_1_r1,kernel28_1_r2,kernel28_1_r3,kernel28_1_r4,kernel28_1_r5]
end SharpPlanar.CachedData

end OAI
end


