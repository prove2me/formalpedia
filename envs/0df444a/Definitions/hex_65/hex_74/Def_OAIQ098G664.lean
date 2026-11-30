-- Prove2me | Definitions.hex_65.hex_74.Def_OAIQ098G664
-- name    : OAIQ098G664
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:51:33.376984+00:00
-- url     : https://prove2.me/theorems/65740c02-2cc6-4787-aec3-3f413e9ab8b2
-- title:
--   Definitions bundle OAIQ098G664 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 5 declarations of OpenAI's Lean: 5 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hk3_0_12`, `OAI.SharpPlanar.CachedData.hk3_0_13`, `OAI.SharpPlanar.CachedData.hk4_0_12`, `OAI.SharpPlanar.CachedData.hk4_0_13`, `OAI.SharpPlanar.CachedData.hk4_0_14`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders3`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders3.lean), [`PlanarPacking_Certificate_HighHeaders4`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders4.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G053`, `OAIQ098G387` and `OAIQ098G408` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1217` and `OAIQ098G1237`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_82.hex_ac.Def_OAIQ098G053
import Definitions.hex_fc.hex_c9.Def_OAIQ098G387
import Definitions.hex_cf.hex_04.Def_OAIQ098G408

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders3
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
noncomputable def hk3_0_12 (j : Fin 6) (i k : Fin 16) : CBox := (power3 j i k).conj.mul (mpower0_12 j i k)
noncomputable def hk3_0_13 (j : Fin 6) (i k : Fin 16) : CBox := (power3 j i k).conj.mul (mpower0_13 j i k)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders4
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
noncomputable def hk4_0_12 (j : Fin 6) (i k : Fin 16) : CBox := (power4 j i k).conj.mul (mpower0_12 j i k)
noncomputable def hk4_0_13 (j : Fin 6) (i k : Fin 16) : CBox := (power4 j i k).conj.mul (mpower0_13 j i k)
noncomputable def hk4_0_14 (j : Fin 6) (i k : Fin 16) : CBox := (power4 j i k).conj.mul (mpower0_14 j i k)
end SharpPlanar.CachedData

end OAI
end


