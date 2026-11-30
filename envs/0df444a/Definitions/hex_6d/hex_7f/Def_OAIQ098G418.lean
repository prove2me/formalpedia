-- Prove2me | Definitions.hex_6d.hex_7f.Def_OAIQ098G418
-- name    : OAIQ098G418
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:41:42.201092+00:00
-- url     : https://prove2.me/theorems/6d7fb05a-85e5-4cef-a9f8-f16580697211
-- title:
--   Definitions bundle OAIQ098G418 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3 declarations of OpenAI's Lean: 3 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.mpower0_10_r2`, `OAI.SharpPlanar.CachedData.mpower0_11`, `OAI.SharpPlanar.CachedData.mpower0_11_r0`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_MomentPowers10`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean), [`PlanarPacking_Certificate_MomentPowers15`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers15.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G402` and `OAIQ098G408` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1461`, `OAIQ098G419`, `OAIQ098G421`, `OAIQ098G479`, `OAIQ098G497`, `OAIQ098G514`, `OAIQ098G523`, `OAIQ098G542`, `OAIQ098G578`, `OAIQ098G593`, `OAIQ098G601`, `OAIQ098G625`, `OAIQ098G633`, `OAIQ098G641`, `OAIQ098G649`, `OAIQ098G663`, `OAIQ098G681`, `OAIQ098G704` and `OAIQ098G724`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_88.hex_e3.Def_OAIQ098G402
import Definitions.hex_cf.hex_04.Def_OAIQ098G408

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_MomentPowers10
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
noncomputable def mpower0_10_r2 : Fin 16 → Fin 16 → CBox := ![mpower0_10_r2_0,mpower0_10_r2_1,mpower0_10_r2_2,mpower0_10_r2_3,mpower0_10_r2_4,mpower0_10_r2_5,mpower0_10_r2_6,mpower0_10_r2_7,mpower0_10_r2_8,mpower0_10_r2_9,mpower0_10_r2_10,mpower0_10_r2_11,mpower0_10_r2_12,mpower0_10_r2_13,mpower0_10_r2_14,mpower0_10_r2_15]
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_MomentPowers15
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
noncomputable def mpower0_11_r0 : Fin 16 → Fin 16 → CBox := ![mpower0_11_r0_0,mpower0_11_r0_1,mpower0_11_r0_2,mpower0_11_r0_3,mpower0_11_r0_4,mpower0_11_r0_5,mpower0_11_r0_6,mpower0_11_r0_7,mpower0_11_r0_8,mpower0_11_r0_9,mpower0_11_r0_10,mpower0_11_r0_11,mpower0_11_r0_12,mpower0_11_r0_13,mpower0_11_r0_14,mpower0_11_r0_15]
noncomputable def mpower0_11 : Fin 6 → Fin 16 → Fin 16 → CBox := ![mpower0_11_r0,mpower0_11_r1,mpower0_11_r2,mpower0_11_r3,mpower0_11_r4,mpower0_11_r5]
end SharpPlanar.CachedData

end OAI
end


