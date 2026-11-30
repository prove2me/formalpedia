-- Prove2me | Definitions.hex_e6.hex_6a.Def_OAIQ098G1423
-- name    : OAIQ098G1423
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:23:59.924536+00:00
-- url     : https://prove2.me/theorems/e66a6062-9d46-4f7d-b5d7-81fabd464e2a
-- title:
--   Definitions bundle OAIQ098G1423 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.kernel43_0`, `OAI.SharpPlanar.CachedData.kernel43_0_r5`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_KernelValues50`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues50.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G1418` and `OAIQ098G1422` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1520` and `OAIQ098G1567`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_ad.hex_ae.Def_OAIQ098G1418
import Definitions.hex_32.hex_bf.Def_OAIQ098G1422

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_KernelValues50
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
noncomputable def kernel43_0_r5 : Fin 16 → Fin 16 → CBox := ![kernel43_0_r5_0,kernel43_0_r5_1,kernel43_0_r5_2,kernel43_0_r5_3,kernel43_0_r5_4,kernel43_0_r5_5,kernel43_0_r5_6,kernel43_0_r5_7,kernel43_0_r5_8,kernel43_0_r5_9,kernel43_0_r5_10,kernel43_0_r5_11,kernel43_0_r5_12,kernel43_0_r5_13,kernel43_0_r5_14,kernel43_0_r5_15]
noncomputable def kernel43_0 : Fin 6 → Fin 16 → Fin 16 → CBox := ![kernel43_0_r0,kernel43_0_r1,kernel43_0_r2,kernel43_0_r3,kernel43_0_r4,kernel43_0_r5]
end SharpPlanar.CachedData

end OAI
end


