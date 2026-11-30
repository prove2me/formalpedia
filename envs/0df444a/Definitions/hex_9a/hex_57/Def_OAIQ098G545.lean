-- Prove2me | Definitions.hex_9a.hex_57.Def_OAIQ098G545
-- name    : OAIQ098G545
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T19:49:58.147176+00:00
-- url     : https://prove2.me/theorems/9a57635e-8246-4f9e-bdfb-9e2aeb6884d3
-- title:
--   Definitions bundle OAIQ098G545 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 4 declarations of OpenAI's Lean: 4 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hk1_0_17`, `OAI.SharpPlanar.CachedData.hk1_0_18`, `OAI.SharpPlanar.CachedData.hk1_0_19`, `OAI.SharpPlanar.CachedData.hk1_0_2`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders1`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders1.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G054`, `OAIQ098G387` and `OAIQ098G423` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G936` and `OAIQ098G977`; the statement `OAI.SharpPlanar.CachedData.hk1_0_18_contains_g`; the proof of `OAI.SharpPlanar.CachedData.hk1_0_18_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_38.hex_79.Def_OAIQ098G054
import Definitions.hex_fc.hex_c9.Def_OAIQ098G387
import Definitions.hex_24.hex_a1.Def_OAIQ098G423

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders1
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
noncomputable def hk1_0_2 (j : Fin 6) (i k : Fin 16) : CBox := (power1 j i k).conj.mul (mpower0_2 j i k)
noncomputable def hk1_0_17 (j : Fin 6) (i k : Fin 16) : CBox := (power1 j i k).conj.mul (mpower0_17 j i k)
noncomputable def hk1_0_18 (j : Fin 6) (i k : Fin 16) : CBox := (power1 j i k).conj.mul (mpower0_18 j i k)
noncomputable def hk1_0_19 (j : Fin 6) (i k : Fin 16) : CBox := (power1 j i k).conj.mul (mpower0_19 j i k)
end SharpPlanar.CachedData

end OAI
end


