-- Prove2me | Definitions.hex_25.hex_5a.Def_OAIQ098G1457
-- name    : OAIQ098G1457
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:26:14.780678+00:00
-- url     : https://prove2.me/theorems/255a17f1-87b6-4270-9b47-10b6e5678332
-- title:
--   Definitions bundle OAIQ098G1457 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.kernel99_0`, `OAI.SharpPlanar.CachedData.kernel99_0_r2`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_KernelValues100`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues100.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G1452` and `OAIQ098G1456` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1545` and `OAIQ098G1594`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_cc.hex_b2.Def_OAIQ098G1452
import Definitions.hex_8d.hex_ef.Def_OAIQ098G1456

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_KernelValues100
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
noncomputable def kernel99_0_r2 : Fin 16 → Fin 16 → CBox := ![kernel99_0_r2_0,kernel99_0_r2_1,kernel99_0_r2_2,kernel99_0_r2_3,kernel99_0_r2_4,kernel99_0_r2_5,kernel99_0_r2_6,kernel99_0_r2_7,kernel99_0_r2_8,kernel99_0_r2_9,kernel99_0_r2_10,kernel99_0_r2_11,kernel99_0_r2_12,kernel99_0_r2_13,kernel99_0_r2_14,kernel99_0_r2_15]
noncomputable def kernel99_0 : Fin 6 → Fin 16 → Fin 16 → CBox := ![kernel99_0_r0,kernel99_0_r1,kernel99_0_r2,kernel99_0_r3,kernel99_0_r4,kernel99_0_r5]
end SharpPlanar.CachedData

end OAI
end


