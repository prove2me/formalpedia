-- Prove2me | Definitions.hex_ea.hex_13.Def_OAIQ098G353
-- name    : OAIQ098G353
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T21:13:40.835428+00:00
-- url     : https://prove2.me/theorems/ea13abe7-d41a-4bd6-9588-62af50d06113
-- title:
--   Definitions bundle OAIQ098G353 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3 declarations of OpenAI's Lean: 3 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.power94`, `OAI.SharpPlanar.CachedData.power94_r5`, `OAI.SharpPlanar.CachedData.power95Expr`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_Powers100`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Powers100.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G349` and `OAIQ098G352` of this split.
--
--   **Imported by** (directly, in this split): the statement `OAI.SharpPlanar.CachedData.power94_contains_g`; the proofs of `OAI.SharpPlanar.CachedData.column100_0_contains_g`, `OAI.SharpPlanar.CachedData.column100_1_contains_g`, `OAI.SharpPlanar.CachedData.column99_0_contains_g`, `OAI.SharpPlanar.CachedData.column99_1_contains_g`, `OAI.SharpPlanar.CachedData.power94_contains_g`, `OAI.SharpPlanar.CachedData.tableTerm96_contains_g`, `OAI.SharpPlanar.CachedData.tableTerm97_contains_g`, `OAI.SharpPlanar.Numerical.U96.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U96.entry0_1_contains_g`, `OAI.SharpPlanar.Numerical.U96.entry1_0_contains_g`, `OAI.SharpPlanar.Numerical.U96.entry2_0_contains_g`, `OAI.SharpPlanar.Numerical.U96.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U96.entry3_1_contains_g`, `OAI.SharpPlanar.Numerical.U96.entry4_0_contains_g`, `OAI.SharpPlanar.Numerical.U96.entry4_1_contains_g`, `OAI.SharpPlanar.Numerical.U96.entry5_0_contains_g`, `OAI.SharpPlanar.Numerical.U96.entry5_1_contains_g`, `OAI.SharpPlanar.Numerical.U96.wuminus_column_g`, `OAI.SharpPlanar.Numerical.U96.wuplus_column_g`, `OAI.SharpPlanar.Numerical.U97.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U97.entry0_1_contains_g`, `OAI.SharpPlanar.Numerical.U97.entry1_1_contains_g`, `OAI.SharpPlanar.Numerical.U97.entry2_1_contains_g`, `OAI.SharpPlanar.Numerical.U97.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U97.entry3_1_contains_g`, `OAI.SharpPlanar.Numerical.U97.entry4_1_contains_g`, `OAI.SharpPlanar.Numerical.U97.entry5_1_contains_g`, `OAI.SharpPlanar.Numerical.U97.wuminus_column_g` and `OAI.SharpPlanar.Numerical.U97.wuplus_column_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_f0.hex_96.Def_OAIQ098G349
import Definitions.hex_c6.hex_4a.Def_OAIQ098G352

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Powers100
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
noncomputable def power94_r5 : Fin 16 → Fin 16 → CBox := ![power94_r5_0,power94_r5_1,power94_r5_2,power94_r5_3,power94_r5_4,power94_r5_5,power94_r5_6,power94_r5_7,power94_r5_8,power94_r5_9,power94_r5_10,power94_r5_11,power94_r5_12,power94_r5_13,power94_r5_14,power94_r5_15]
noncomputable def power94 : Fin 6 → Fin 16 → Fin 16 → CBox := ![power94_r0,power94_r1,power94_r2,power94_r3,power94_r4,power94_r5]
noncomputable def power95Expr (j : Fin 6) (i k : Fin 16) : CBox := (power94 j i k).mul (gridRows j i k).direct
end SharpPlanar.CachedData

end OAI
end


