-- Prove2me | Definitions.hex_9a.hex_7e.Def_OAIQ098G621
-- name    : OAIQ098G621
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:54:05.163541+00:00
-- url     : https://prove2.me/theorems/9a7edc20-c799-4817-b569-9c209c277798
-- title:
--   Definitions bundle OAIQ098G621 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 6 declarations of OpenAI's Lean: 6 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hk28_1_6`, `OAI.SharpPlanar.CachedData.hk28_1_7`, `OAI.SharpPlanar.CachedData.hk31_1_6`, `OAI.SharpPlanar.CachedData.hk31_1_7`, `OAI.SharpPlanar.CachedData.hk33_1_6`, `OAI.SharpPlanar.CachedData.hk33_1_7`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders28`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders28.lean), [`PlanarPacking_Certificate_HighHeaders31`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders31.lean), [`PlanarPacking_Certificate_HighHeaders33`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders33.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G470` and `OAIQ098G608` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1114` and `OAIQ098G1123`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_ef.hex_48.Def_OAIQ098G470
import Definitions.hex_c9.hex_48.Def_OAIQ098G608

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
open IntegerIntervals IntegerBasis IntegerGrid
noncomputable def hk28_1_6 (j : Fin 6) (i k : Fin 16) : CBox := (kernel28_0 j i k).mul (mpower1_6 j i k)
noncomputable def hk28_1_7 (j : Fin 6) (i k : Fin 16) : CBox := (kernel28_0 j i k).mul (mpower1_7 j i k)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders31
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
noncomputable def hk31_1_6 (j : Fin 6) (i k : Fin 16) : CBox := (kernel31_0 j i k).mul (mpower1_6 j i k)
noncomputable def hk31_1_7 (j : Fin 6) (i k : Fin 16) : CBox := (kernel31_0 j i k).mul (mpower1_7 j i k)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders33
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
noncomputable def hk33_1_6 (j : Fin 6) (i k : Fin 16) : CBox := (kernel33_0 j i k).mul (mpower1_6 j i k)
noncomputable def hk33_1_7 (j : Fin 6) (i k : Fin 16) : CBox := (kernel33_0 j i k).mul (mpower1_7 j i k)
end SharpPlanar.CachedData

end OAI
end


