-- Prove2me | Definitions.hex_7c.hex_0f.Def_OAIQ098G285
-- name    : OAIQ098G285
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T22:13:01.18402+00:00
-- url     : https://prove2.me/theorems/7c0f4719-9795-44b2-bc52-0e9d689cfb62
-- title:
--   Definitions bundle OAIQ098G285 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.CachedData.column79_1Expr`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_Columns80`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns80.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G105` and `OAIQ098G282` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.CachedData.tableTerm79_contains_g`, `OAI.SharpPlanar.Numerical.U79.entry0_1_contains_g`, `OAI.SharpPlanar.Numerical.U79.entry1_1_contains_g`, `OAI.SharpPlanar.Numerical.U79.entry2_1_contains_g`, `OAI.SharpPlanar.Numerical.U79.entry3_1_contains_g`, `OAI.SharpPlanar.Numerical.U79.entry4_1_contains_g` and `OAI.SharpPlanar.Numerical.U79.entry5_1_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_51.hex_c9.Def_OAIQ098G105
import Definitions.hex_d7.hex_09.Def_OAIQ098G282

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Columns80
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
noncomputable def column79_1Expr (j : Fin 6) (i k : Fin 16) : CBox := (amp7_1 j i k).mul (power79 j i k)
end SharpPlanar.CachedData

end OAI
end


