-- Prove2me | Definitions.hex_05.hex_e2.Def_OAIQ098G441
-- name    : OAIQ098G441
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T18:42:54.890383+00:00
-- url     : https://prove2.me/theorems/05e22eea-cdaa-4236-b5dd-6e6f30584763
-- title:
--   Definitions bundle OAIQ098G441 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 5 declarations of OpenAI's Lean: 5 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hk0_1_1`, `OAI.SharpPlanar.CachedData.hk0_1_10`, `OAI.SharpPlanar.CachedData.hk0_1_11`, `OAI.SharpPlanar.CachedData.mpower1_1`, `OAI.SharpPlanar.CachedData.mpower1_1_r3`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_HighHeaders0`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders0.lean), [`PlanarPacking_Certificate_MomentPowers5`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G435` and `OAIQ098G440` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ098G1486`, `OAIQ098G553` and `OAIQ098G745`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_50.hex_0b.Def_OAIQ098G435
import Definitions.hex_af.hex_a9.Def_OAIQ098G440

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_MomentPowers5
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
noncomputable def mpower1_1_r3 : Fin 16 → Fin 16 → CBox := ![mpower1_1_r3_0,mpower1_1_r3_1,mpower1_1_r3_2,mpower1_1_r3_3,mpower1_1_r3_4,mpower1_1_r3_5,mpower1_1_r3_6,mpower1_1_r3_7,mpower1_1_r3_8,mpower1_1_r3_9,mpower1_1_r3_10,mpower1_1_r3_11,mpower1_1_r3_12,mpower1_1_r3_13,mpower1_1_r3_14,mpower1_1_r3_15]
noncomputable def mpower1_1 : Fin 6 → Fin 16 → Fin 16 → CBox := ![mpower1_1_r0,mpower1_1_r1,mpower1_1_r2,mpower1_1_r3,mpower1_1_r4,mpower1_1_r5]
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders0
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
noncomputable def hk0_1_1 (j : Fin 6) (i k : Fin 16) : CBox := (kernel0_0 j i k).mul (mpower1_1 j i k)
noncomputable def hk0_1_10 (j : Fin 6) (i k : Fin 16) : CBox := (kernel0_0 j i k).mul (mpower1_10 j i k)
noncomputable def hk0_1_11 (j : Fin 6) (i k : Fin 16) : CBox := (kernel0_0 j i k).mul (mpower1_11 j i k)
end SharpPlanar.CachedData

end OAI
end


