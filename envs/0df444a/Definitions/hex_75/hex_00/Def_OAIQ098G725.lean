-- Prove2me | Definitions.hex_75.hex_00.Def_OAIQ098G725
-- name    : OAIQ098G725
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-09T04:15:30.920194+00:00
-- url     : https://prove2.me/theorems/7500bd05-59b2-429d-ba6f-256c406d141a
-- title:
--   Definitions bundle OAIQ098G725 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3 declarations of OpenAI's Lean: 3 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hk9_0_12`, `OAI.SharpPlanar.CachedData.hk9_0_13`, `OAI.SharpPlanar.CachedData.hk9_0_14`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders9`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders9.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G303`, `OAIQ098G387` and `OAIQ098G408` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1361` and `OAIQ098G1385`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_72.hex_15.Def_OAIQ098G303
import Definitions.hex_fc.hex_c9.Def_OAIQ098G387
import Definitions.hex_cf.hex_04.Def_OAIQ098G408

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders9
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
open IntegerIntervals IntegerBasis IntegerGrid Numerical
noncomputable def hk9_0_12 (j : Fin 6) (i k : Fin 16) : CBox := (power9 j i k).conj.mul (mpower0_12 j i k)
noncomputable def hk9_0_13 (j : Fin 6) (i k : Fin 16) : CBox := (power9 j i k).conj.mul (mpower0_13 j i k)
noncomputable def hk9_0_14 (j : Fin 6) (i k : Fin 16) : CBox := (power9 j i k).conj.mul (mpower0_14 j i k)
end SharpPlanar.CachedData

end OAI
end


