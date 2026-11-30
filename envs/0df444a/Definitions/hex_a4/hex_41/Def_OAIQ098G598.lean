-- Prove2me | Definitions.hex_a4.hex_41.Def_OAIQ098G598
-- name    : OAIQ098G598
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T22:16:20.744034+00:00
-- url     : https://prove2.me/theorems/a441f391-05a1-4a4b-8410-c9ef635b1d3d
-- title:
--   Definitions bundle OAIQ098G598 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hk25_0_7`, `OAI.SharpPlanar.CachedData.hk25_0_8`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders25`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders25.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G249`, `OAIQ098G387` and `OAIQ098G436` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1059` and `OAIQ098G1069`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_8a.hex_79.Def_OAIQ098G249
import Definitions.hex_fc.hex_c9.Def_OAIQ098G387
import Definitions.hex_5b.hex_f8.Def_OAIQ098G436

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders25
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
noncomputable def hk25_0_7 (j : Fin 6) (i k : Fin 16) : CBox := (power25 j i k).conj.mul (mpower0_7 j i k)
noncomputable def hk25_0_8 (j : Fin 6) (i k : Fin 16) : CBox := (power25 j i k).conj.mul (mpower0_8 j i k)
end SharpPlanar.CachedData

end OAI
end


