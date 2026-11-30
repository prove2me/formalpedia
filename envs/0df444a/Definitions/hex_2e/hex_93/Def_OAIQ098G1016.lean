-- Prove2me | Definitions.hex_2e.hex_93.Def_OAIQ098G1016
-- name    : OAIQ098G1016
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T20:03:46.719498+00:00
-- url     : https://prove2.me/theorems/2e931642-0cdf-4e0f-8888-dd152f11e139
-- title:
--   Definitions bundle OAIQ098G1016 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 4 declarations of OpenAI's Lean: 4 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hm21_0_0_3.chunk`, `OAI.SharpPlanar.CachedData.hm21_0_0_4.chunk`, `OAI.SharpPlanar.CachedData.hm24_0_0_3.chunk`, `OAI.SharpPlanar.CachedData.hm24_0_0_4.chunk`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_LowBlock21_0`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock21_0.lean), [`PlanarPacking_Certificate_LowBlock24_0`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock24_0.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G018`, `OAIQ098G395` and `OAIQ098G581` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.Bernstein21.N0_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_left.t2_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_right.t2_contains_g`, `OAI.SharpPlanar.Bernstein24.N0_left.t2_contains_g`, `OAI.SharpPlanar.Bernstein24.N0_right.t2_contains_g` and `OAI.SharpPlanar.CachedData.hm24_0_0_3.realContains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_13.hex_90.Def_OAIQ098G018
import Definitions.hex_f4.hex_94.Def_OAIQ098G395
import Definitions.hex_38.hex_c8.Def_OAIQ098G581

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_LowBlock21_0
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
namespace hm21_0_0_3
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density0 j i k).mul (hk21_0_3 j i k))
end hm21_0_0_3
namespace hm21_0_0_4
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density0 j i k).mul (hk21_0_4 j i k))
end hm21_0_0_4
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_LowBlock24_0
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
namespace hm24_0_0_3
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density0 j i k).mul (hk24_0_3 j i k))
end hm24_0_0_3
namespace hm24_0_0_4
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density0 j i k).mul (hk24_0_4 j i k))
end hm24_0_0_4
end SharpPlanar.CachedData

end OAI
end


