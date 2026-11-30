-- Prove2me | Definitions.hex_8d.hex_87.Def_OAIQ098G606
-- name    : OAIQ098G606
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T21:25:39.227134+00:00
-- url     : https://prove2.me/theorems/8d8711c4-a145-4e78-898c-e117b2de66b9
-- title:
--   Definitions bundle OAIQ098G606 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 4 declarations of OpenAI's Lean: 4 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hk27_0_7`, `OAI.SharpPlanar.CachedData.hk27_0_8`, `OAI.SharpPlanar.CachedData.hk28_0_7`, `OAI.SharpPlanar.CachedData.hk28_0_8`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders27`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders27.lean), [`PlanarPacking_Certificate_HighHeaders28`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders28.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G248`, `OAIQ098G387` and `OAIQ098G436` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1079` and `OAIQ098G1096`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_8a.hex_4c.Def_OAIQ098G248
import Definitions.hex_fc.hex_c9.Def_OAIQ098G387
import Definitions.hex_5b.hex_f8.Def_OAIQ098G436

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders27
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
noncomputable def hk27_0_7 (j : Fin 6) (i k : Fin 16) : CBox := (power27 j i k).conj.mul (mpower0_7 j i k)
noncomputable def hk27_0_8 (j : Fin 6) (i k : Fin 16) : CBox := (power27 j i k).conj.mul (mpower0_8 j i k)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders28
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
noncomputable def hk28_0_7 (j : Fin 6) (i k : Fin 16) : CBox := (power28 j i k).conj.mul (mpower0_7 j i k)
noncomputable def hk28_0_8 (j : Fin 6) (i k : Fin 16) : CBox := (power28 j i k).conj.mul (mpower0_8 j i k)
end SharpPlanar.CachedData

end OAI
end


