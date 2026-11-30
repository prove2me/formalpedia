-- Prove2me | Definitions.hex_30.hex_60.Def_OAIQ098G191
-- name    : OAIQ098G191
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T20:54:49.811206+00:00
-- url     : https://prove2.me/theorems/30603251-312e-4968-9ab2-ed4d2dd282ad
-- title:
--   Definitions bundle OAIQ098G191 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 10 declarations of OpenAI's Lean: 10 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.cm60_1_0_0.chunk`, `OAI.SharpPlanar.CachedData.cm60_1_0_0.s0`, `OAI.SharpPlanar.CachedData.cm60_1_0_0.sums`, `OAI.SharpPlanar.CachedData.cm60_1_0_1.chunk`, `OAI.SharpPlanar.CachedData.cm60_3_0_0.chunk`, `OAI.SharpPlanar.CachedData.cm60_3_0_1.chunk`, `OAI.SharpPlanar.CachedData.cm60_4_0_0.chunk`, `OAI.SharpPlanar.CachedData.cm60_4_0_1.chunk`, `OAI.SharpPlanar.CachedData.column60_0`, `OAI.SharpPlanar.CachedData.column60_0_r5`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_Columns60`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns60.lean), [`PlanarPacking_Certificate_UMoments60`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/UMoments60.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G188` and `OAIQ098G190` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ098G385`; the statement `OAI.SharpPlanar.CachedData.column60_0_contains_g`; the proofs of `OAI.SharpPlanar.CachedData.column60_0_contains_g`, `OAI.SharpPlanar.Numerical.U60.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U60.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U60.wuminus_column_g` and `OAI.SharpPlanar.Numerical.U60.wuplus_column_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_93.hex_d0.Def_OAIQ098G188
import Definitions.hex_bc.hex_52.Def_OAIQ098G190

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Columns60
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
noncomputable def column60_0_r5 : Fin 16 → Fin 16 → CBox := ![column60_0_r5_0,column60_0_r5_1,column60_0_r5_2,column60_0_r5_3,column60_0_r5_4,column60_0_r5_5,column60_0_r5_6,column60_0_r5_7,column60_0_r5_8,column60_0_r5_9,column60_0_r5_10,column60_0_r5_11,column60_0_r5_12,column60_0_r5_13,column60_0_r5_14,column60_0_r5_15]
noncomputable def column60_0 : Fin 6 → Fin 16 → Fin 16 → CBox := ![column60_0_r0,column60_0_r1,column60_0_r2,column60_0_r3,column60_0_r4,column60_0_r5]
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_UMoments60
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
namespace cm60_1_0_0
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column60_0 j i k).mul (kernel1_0 j i k))
noncomputable def s0 : Fin 16 → CBox := ![s0_0,s0_1,s0_2,s0_3,s0_4,s0_5,s0_6,s0_7,s0_8,s0_9,s0_10,s0_11,s0_12,s0_13,s0_14,s0_15]
noncomputable def sums : Fin 6 → Fin 16 → CBox := ![s0,s1,s2,s3,s4,s5]
end cm60_1_0_0
namespace cm60_1_0_1
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column60_0 j i k).mul (kernel1_1 j i k))
end cm60_1_0_1
namespace cm60_3_0_0
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column60_0 j i k).mul (kernel3_0 j i k))
end cm60_3_0_0
namespace cm60_3_0_1
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column60_0 j i k).mul (kernel3_1 j i k))
end cm60_3_0_1
namespace cm60_4_0_0
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column60_0 j i k).mul (kernel4_0 j i k))
end cm60_4_0_0
namespace cm60_4_0_1
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (column60_0 j i k).mul (kernel4_1 j i k))
end cm60_4_0_1
end SharpPlanar.CachedData

end OAI
end


