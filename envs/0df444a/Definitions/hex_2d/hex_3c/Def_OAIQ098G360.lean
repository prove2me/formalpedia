-- Prove2me | Definitions.hex_2d.hex_3c.Def_OAIQ098G360
-- name    : OAIQ098G360
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T21:13:57.448207+00:00
-- url     : https://prove2.me/theorems/2d3cb6bc-a41e-4886-adb4-e973b24c74a5
-- title:
--   Definitions bundle OAIQ098G360 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3 declarations of OpenAI's Lean: 3 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.trans11`, `OAI.SharpPlanar.CachedData.trans11_r2`, `OAI.SharpPlanar.CachedData.trans12Expr`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_TransformedPowers20`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TransformedPowers20.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G352` and `OAIQ098G359` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.CachedData.kernel12_0_contains_g`, `OAI.SharpPlanar.CachedData.kernel12_1_contains_g`, `OAI.SharpPlanar.CachedData.kernel13_0_contains_g`, `OAI.SharpPlanar.CachedData.kernel13_1_contains_g` and `OAI.SharpPlanar.CachedData.trans15_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_c6.hex_4a.Def_OAIQ098G352
import Definitions.hex_c8.hex_d9.Def_OAIQ098G359

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TransformedPowers20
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
noncomputable def trans11_r2 : Fin 16 → Fin 16 → CBox := ![trans11_r2_0,trans11_r2_1,trans11_r2_2,trans11_r2_3,trans11_r2_4,trans11_r2_5,trans11_r2_6,trans11_r2_7,trans11_r2_8,trans11_r2_9,trans11_r2_10,trans11_r2_11,trans11_r2_12,trans11_r2_13,trans11_r2_14,trans11_r2_15]
noncomputable def trans11 : Fin 6 → Fin 16 → Fin 16 → CBox := ![trans11_r0,trans11_r1,trans11_r2,trans11_r3,trans11_r4,trans11_r5]
noncomputable def trans12Expr (j : Fin 6) (i k : Fin 16) : CBox := (trans11 j i k).mul (transStep j i k)
end SharpPlanar.CachedData

end OAI
end


