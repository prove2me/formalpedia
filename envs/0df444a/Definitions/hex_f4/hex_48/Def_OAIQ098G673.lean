-- Prove2me | Definitions.hex_f4.hex_48.Def_OAIQ098G673
-- name    : OAIQ098G673
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T19:59:48.550622+00:00
-- url     : https://prove2.me/theorems/f4489a81-2bfe-418b-8327-5481a79d6f4a
-- title:
--   Definitions bundle OAIQ098G673 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.CachedData.hk3_1_2`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders3`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders3.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G027` and `OAIQ098G455` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1228` and `OAIQ098G1248`; the statement `OAI.SharpPlanar.CachedData.hk3_1_2_contains_g`; the proof of `OAI.SharpPlanar.CachedData.hk3_1_2_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_9f.hex_dc.Def_OAIQ098G027
import Definitions.hex_8c.hex_e4.Def_OAIQ098G455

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
noncomputable def hk3_1_2 (j : Fin 6) (i k : Fin 16) : CBox := (kernel3_0 j i k).mul (mpower1_2 j i k)
end SharpPlanar.CachedData

end OAI
end


