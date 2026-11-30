-- Prove2me | Definitions.hex_71.hex_f1.Def_OAIQ098G409
-- name    : OAIQ098G409
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:40:58.965302+00:00
-- url     : https://prove2.me/theorems/71f1e8bb-53a8-457a-bd1f-debce095b6cf
-- title:
--   Definitions bundle OAIQ098G409 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.CachedData.density1_r5`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_TableDensity1Panel5`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TableDensity1Panel5.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G406` and `OAIQ098G408` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ098G410`; the statement `OAI.SharpPlanar.CachedData.density1_r5_eq_g`; the proof of `OAI.SharpPlanar.CachedData.density1_r5_eq_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_b4.hex_35.Def_OAIQ098G406
import Definitions.hex_cf.hex_04.Def_OAIQ098G408

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity1Panel5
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
noncomputable def density1_r5 : Fin 16 → Fin 16 → CBox := ![density1_r5_0,density1_r5_1,density1_r5_2,density1_r5_3,density1_r5_4,density1_r5_5,density1_r5_6,density1_r5_7,density1_r5_8,density1_r5_9,density1_r5_10,density1_r5_11,density1_r5_12,density1_r5_13,density1_r5_14,density1_r5_15]
end SharpPlanar.CachedData

end OAI
end


