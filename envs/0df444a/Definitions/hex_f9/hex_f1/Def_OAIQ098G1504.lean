-- Prove2me | Definitions.hex_f9.hex_f1.Def_OAIQ098G1504
-- name    : OAIQ098G1504
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T20:29:48.136199+00:00
-- url     : https://prove2.me/theorems/f9f18397-9ad6-469f-b135-67e0a9b1f128
-- title:
--   Definitions bundle OAIQ098G1504 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.tm0_1_0.chunk`, `OAI.SharpPlanar.CachedData.tm0_1_1.chunk`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_TableMoments1`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TableMoments1.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G018`, `OAIQ098G023` and `OAIQ098G395` of this split.
--
--   **Imported by** (directly, in this split): the proof of `OAI.SharpPlanar.residual_finite_central_1_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_13.hex_90.Def_OAIQ098G018
import Definitions.hex_cc.hex_d2.Def_OAIQ098G023
import Definitions.hex_f4.hex_94.Def_OAIQ098G395

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableMoments1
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
namespace tm0_1_0
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density0 j i k).mul (kernel1_0 j i k))
end tm0_1_0

namespace tm0_1_1
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density0 j i k).mul (kernel1_1 j i k))
end tm0_1_1

end SharpPlanar.CachedData

end OAI
end


