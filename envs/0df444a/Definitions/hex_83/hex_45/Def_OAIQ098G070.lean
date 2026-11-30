-- Prove2me | Definitions.hex_83.hex_45.Def_OAIQ098G070
-- name    : OAIQ098G070
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T19:01:49.488145+00:00
-- url     : https://prove2.me/theorems/8345d416-8192-45cc-bfc3-0358e5d6c2fd
-- title:
--   Definitions bundle OAIQ098G070 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.CachedData.trans2Expr`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_TransformedPowers10`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TransformedPowers10.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G060` and `OAIQ098G064` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.CachedData.kernel3_0_contains_g`, `OAI.SharpPlanar.CachedData.kernel3_1_contains_g`, `OAI.SharpPlanar.CachedData.kernel4_0_contains_g`, `OAI.SharpPlanar.CachedData.kernel4_1_contains_g`, `OAI.SharpPlanar.CachedData.kernel7_0_contains_g`, `OAI.SharpPlanar.CachedData.kernel7_1_contains_g` and `OAI.SharpPlanar.CachedData.trans8_contains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_db.hex_1b.Def_OAIQ098G060
import Definitions.hex_4f.hex_4b.Def_OAIQ098G064

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TransformedPowers10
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
noncomputable def trans2Expr (j : Fin 6) (i k : Fin 16) : CBox := (trans1 j i k).mul (transStep j i k)
end SharpPlanar.CachedData

end OAI
end


