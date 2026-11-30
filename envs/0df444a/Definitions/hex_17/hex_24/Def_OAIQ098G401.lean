-- Prove2me | Definitions.hex_17.hex_24.Def_OAIQ098G401
-- name    : OAIQ098G401
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:39:01.109676+00:00
-- url     : https://prove2.me/theorems/1724ed04-d82c-40ab-9b3e-dcd21cdd56ad
-- title:
--   Definitions bundle OAIQ098G401 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.CachedData.density1_r1`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_TableDensity1Panel1`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TableDensity1Panel1.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G398` and `OAIQ098G400` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ098G410`; the statement `OAI.SharpPlanar.CachedData.density1_r1_eq_g`; the proof of `OAI.SharpPlanar.CachedData.density1_r1_eq_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_5e.hex_ca.Def_OAIQ098G398
import Definitions.hex_4d.hex_20.Def_OAIQ098G400

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity1Panel1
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
noncomputable def density1_r1 : Fin 16 → Fin 16 → CBox := ![density1_r1_0,density1_r1_1,density1_r1_2,density1_r1_3,density1_r1_4,density1_r1_5,density1_r1_6,density1_r1_7,density1_r1_8,density1_r1_9,density1_r1_10,density1_r1_11,density1_r1_12,density1_r1_13,density1_r1_14,density1_r1_15]
end SharpPlanar.CachedData

end OAI
end


