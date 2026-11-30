-- Prove2me | Definitions.hex_1d.hex_4d.Def_OAIQ098G1419
-- name    : OAIQ098G1419
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:22:02.993813+00:00
-- url     : https://prove2.me/theorems/1d4d2d56-c0bc-49b2-8296-6ef70587e95c
-- title:
--   Definitions bundle OAIQ098G1419 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 4 declarations of OpenAI's Lean: 4 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.kernel36_1`, `OAI.SharpPlanar.CachedData.kernel36_1_r5`, `OAI.SharpPlanar.CachedData.trans37`, `OAI.SharpPlanar.CachedData.trans37_r0`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_KernelValues40`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues40.lean), [`PlanarPacking_Certificate_TransformedPowers40`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TransformedPowers40.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G1415` and `OAIQ098G1418` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1420`, `OAIQ098G1515`, `OAIQ098G1563` and `OAIQ098G1611`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_7d.hex_b5.Def_OAIQ098G1415
import Definitions.hex_ad.hex_ae.Def_OAIQ098G1418

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TransformedPowers40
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
noncomputable def trans37_r0 : Fin 16 → Fin 16 → CBox := ![trans37_r0_0,trans37_r0_1,trans37_r0_2,trans37_r0_3,trans37_r0_4,trans37_r0_5,trans37_r0_6,trans37_r0_7,trans37_r0_8,trans37_r0_9,trans37_r0_10,trans37_r0_11,trans37_r0_12,trans37_r0_13,trans37_r0_14,trans37_r0_15]
noncomputable def trans37 : Fin 6 → Fin 16 → Fin 16 → CBox := ![trans37_r0,trans37_r1,trans37_r2,trans37_r3,trans37_r4,trans37_r5]
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_KernelValues40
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
noncomputable def kernel36_1_r5 : Fin 16 → Fin 16 → CBox := ![kernel36_1_r5_0,kernel36_1_r5_1,kernel36_1_r5_2,kernel36_1_r5_3,kernel36_1_r5_4,kernel36_1_r5_5,kernel36_1_r5_6,kernel36_1_r5_7,kernel36_1_r5_8,kernel36_1_r5_9,kernel36_1_r5_10,kernel36_1_r5_11,kernel36_1_r5_12,kernel36_1_r5_13,kernel36_1_r5_14,kernel36_1_r5_15]
noncomputable def kernel36_1 : Fin 6 → Fin 16 → Fin 16 → CBox := ![kernel36_1_r0,kernel36_1_r1,kernel36_1_r2,kernel36_1_r3,kernel36_1_r4,kernel36_1_r5]
end SharpPlanar.CachedData

end OAI
end


