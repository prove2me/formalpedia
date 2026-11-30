-- Prove2me | Definitions.hex_71.hex_78.Def_OAIQ098G732
-- name    : OAIQ098G732
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T21:30:33.26846+00:00
-- url     : https://prove2.me/theorems/7178b3ec-e92b-4c8a-8055-4cd74b50db07
-- title:
--   Definitions bundle OAIQ098G732 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hk9_1_10`, `OAI.SharpPlanar.CachedData.hk9_1_11`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders9`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders9.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G123` and `OAIQ098G440` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1370` and `OAIQ098G1394`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_bc.hex_f8.Def_OAIQ098G123
import Definitions.hex_af.hex_a9.Def_OAIQ098G440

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
open IntegerIntervals IntegerBasis IntegerGrid
noncomputable def hk9_1_10 (j : Fin 6) (i k : Fin 16) : CBox := (kernel9_0 j i k).mul (mpower1_10 j i k)
noncomputable def hk9_1_11 (j : Fin 6) (i k : Fin 16) : CBox := (kernel9_0 j i k).mul (mpower1_11 j i k)
end SharpPlanar.CachedData

end OAI
end


