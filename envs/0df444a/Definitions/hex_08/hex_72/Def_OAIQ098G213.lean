-- Prove2me | Definitions.hex_08.hex_72.Def_OAIQ098G213
-- name    : OAIQ098G213
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-09T03:45:37.330527+00:00
-- url     : https://prove2.me/theorems/08720021-8058-4b5e-9463-8ed3257939d1
-- title:
--   Definitions bundle OAIQ098G213 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 8 declarations of OpenAI's Lean: 8 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.cm7_1_0_0.chunk`, `OAI.SharpPlanar.CachedData.cm7_1_0_1.chunk`, `OAI.SharpPlanar.CachedData.cm7_3_0_0.chunk`, `OAI.SharpPlanar.CachedData.cm7_3_0_1.chunk`, `OAI.SharpPlanar.CachedData.cm7_4_0_0.chunk`, `OAI.SharpPlanar.CachedData.cm7_4_0_1.chunk`, `OAI.SharpPlanar.CachedData.column7_0`, `OAI.SharpPlanar.CachedData.column7_0_r3`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_Columns10`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns10.lean), [`PlanarPacking_Certificate_UMoments7`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/UMoments7.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G210` and `OAIQ098G212` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ098G385`; the proofs of `OAI.SharpPlanar.Numerical.U7.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U7.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U7.wuminus_column_g` and `OAI.SharpPlanar.Numerical.U7.wuplus_column_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_f4.hex_be.Def_OAIQ098G210
import Definitions.hex_54.hex_94.Def_OAIQ098G212

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Columns10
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
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
noncomputable def column7_0_r3 : Fin 16 → Fin 16 → CBox := ![column7_0_r3_0,column7_0_r3_1,column7_0_r3_2,column7_0_r3_3,column7_0_r3_4,column7_0_r3_5,column7_0_r3_6,column7_0_r3_7,column7_0_r3_8,column7_0_r3_9,column7_0_r3_10,column7_0_r3_11,column7_0_r3_12,column7_0_r3_13,column7_0_r3_14,column7_0_r3_15]
noncomputable def column7_0 : Fin 6 → Fin 16 → Fin 16 → CBox := ![column7_0_r0,column7_0_r1,column7_0_r2,column7_0_r3,column7_0_r4,column7_0_r5]
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_UMoments7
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
namespace cm7_1_0_0
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column7_0 j i k).mul (kernel1_0 j i k))
end cm7_1_0_0
namespace cm7_1_0_1
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column7_0 j i k).mul (kernel1_1 j i k))
end cm7_1_0_1
namespace cm7_3_0_0
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column7_0 j i k).mul (kernel3_0 j i k))
end cm7_3_0_0
namespace cm7_3_0_1
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column7_0 j i k).mul (kernel3_1 j i k))
end cm7_3_0_1
namespace cm7_4_0_0
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column7_0 j i k).mul (kernel4_0 j i k))
end cm7_4_0_0
namespace cm7_4_0_1
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column7_0 j i k).mul (kernel4_1 j i k))
end cm7_4_0_1
end SharpPlanar.CachedData

end OAI
end


