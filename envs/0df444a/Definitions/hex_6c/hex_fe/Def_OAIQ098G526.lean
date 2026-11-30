-- Prove2me | Definitions.hex_6c.hex_fe.Def_OAIQ098G526
-- name    : OAIQ098G526
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T21:23:45.532596+00:00
-- url     : https://prove2.me/theorems/6cfe84db-f576-40b2-80e9-72f596dfda93
-- title:
--   Definitions bundle OAIQ098G526 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hk19_0_3`, `OAI.SharpPlanar.CachedData.hk19_0_4`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders19`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders19.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G243`, `OAIQ098G387` and `OAIQ098G432` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G899` and `OAIQ098G917`; the statement `OAI.SharpPlanar.CachedData.hk19_0_3_contains_g`; the proof of `OAI.SharpPlanar.CachedData.hk19_0_3_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_25.hex_a6.Def_OAIQ098G243
import Definitions.hex_fc.hex_c9.Def_OAIQ098G387
import Definitions.hex_c8.hex_ba.Def_OAIQ098G432

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders19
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
noncomputable def hk19_0_3 (j : Fin 6) (i k : Fin 16) : CBox := (power19 j i k).conj.mul (mpower0_3 j i k)
noncomputable def hk19_0_4 (j : Fin 6) (i k : Fin 16) : CBox := (power19 j i k).conj.mul (mpower0_4 j i k)
end SharpPlanar.CachedData

end OAI
end


