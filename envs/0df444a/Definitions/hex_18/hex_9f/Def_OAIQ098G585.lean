-- Prove2me | Definitions.hex_18.hex_9f.Def_OAIQ098G585
-- name    : OAIQ098G585
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:51:05.777207+00:00
-- url     : https://prove2.me/theorems/189f01f5-b464-44d0-becd-51d907f62704
-- title:
--   Definitions bundle OAIQ098G585 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 4 declarations of OpenAI's Lean: 4 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hk21_1_10`, `OAI.SharpPlanar.CachedData.hk21_1_11`, `OAI.SharpPlanar.CachedData.hk24_1_10`, `OAI.SharpPlanar.CachedData.hk24_1_11`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders21`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders21.lean), [`PlanarPacking_Certificate_HighHeaders24`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders24.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G440` and `OAIQ098G567` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1020` and `OAIQ098G1038`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_af.hex_a9.Def_OAIQ098G440
import Definitions.hex_ac.hex_f8.Def_OAIQ098G567

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders21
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
noncomputable def hk21_1_10 (j : Fin 6) (i k : Fin 16) : CBox := (kernel21_0 j i k).mul (mpower1_10 j i k)
noncomputable def hk21_1_11 (j : Fin 6) (i k : Fin 16) : CBox := (kernel21_0 j i k).mul (mpower1_11 j i k)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders24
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
noncomputable def hk24_1_10 (j : Fin 6) (i k : Fin 16) : CBox := (kernel24_0 j i k).mul (mpower1_10 j i k)
noncomputable def hk24_1_11 (j : Fin 6) (i k : Fin 16) : CBox := (kernel24_0 j i k).mul (mpower1_11 j i k)
end SharpPlanar.CachedData

end OAI
end


