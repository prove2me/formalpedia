-- Prove2me | Definitions.hex_6f.hex_a7.Def_OAIQ098G744
-- name    : OAIQ098G744
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:55:18.144545+00:00
-- url     : https://prove2.me/theorems/6fa770e8-9314-4e01-9011-6795fb8b8d40
-- title:
--   Definitions bundle OAIQ098G744 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2 declarations of OpenAI's Lean: 2 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hm0_0_1_0.s0`, `OAI.SharpPlanar.CachedData.hm0_0_1_0.sums`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighMoments0_4`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighMoments0_4.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G423`, `OAIQ098G435`, `OAIQ098G440`, `OAIQ098G442`, `OAIQ098G454`, `OAIQ098G466`, `OAIQ098G567` and `OAIQ098G656` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.exactLeft_origin_positive_g` and `OAI.SharpPlanar.halfSign_0_N1_right_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_24.hex_a1.Def_OAIQ098G423
import Definitions.hex_50.hex_0b.Def_OAIQ098G435
import Definitions.hex_af.hex_a9.Def_OAIQ098G440
import Definitions.hex_4e.hex_e7.Def_OAIQ098G442
import Definitions.hex_c6.hex_d1.Def_OAIQ098G454
import Definitions.hex_16.hex_c4.Def_OAIQ098G466
import Definitions.hex_ac.hex_f8.Def_OAIQ098G567
import Definitions.hex_ea.hex_7e.Def_OAIQ098G656

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighMoments0_4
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
namespace hm0_0_1_0
noncomputable def s0 : Fin 16 → CBox := ![s0_0,s0_1,s0_2,s0_3,s0_4,s0_5,s0_6,s0_7,s0_8,s0_9,s0_10,s0_11,s0_12,s0_13,s0_14,s0_15]
noncomputable def sums : Fin 6 → Fin 16 → CBox := ![s0,s1,s2,s3,s4,s5]
end hm0_0_1_0
end SharpPlanar.CachedData

end OAI
end


