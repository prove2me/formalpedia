-- Prove2me | Definitions.hex_03.hex_c6.Def_OAIQ098G1150
-- name    : OAIQ098G1150
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T22:00:25.116869+00:00
-- url     : https://prove2.me/theorems/03c6964e-ec98-4279-a69c-78970906f50f
-- title:
--   Definitions bundle OAIQ098G1150 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 4 declarations of OpenAI's Lean: 4 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hm33_0_0_3.chunk`, `OAI.SharpPlanar.CachedData.hm33_0_0_4.chunk`, `OAI.SharpPlanar.CachedData.hm36_0_0_3.chunk`, `OAI.SharpPlanar.CachedData.hm36_0_0_4.chunk`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_LowBlock33_0`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock33_0.lean), [`PlanarPacking_Certificate_LowBlock36_0`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock36_0.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G395` and `OAIQ098G636` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.Bernstein36.N0_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein36.N0_left.t2_contains_g`, `OAI.SharpPlanar.Bernstein36.N0_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein36.N0_right.t2_contains_g`, `OAI.SharpPlanar.CachedData.hm33_0_0_3.realContains_g` and `OAI.SharpPlanar.CachedData.hm33_0_0_4.realContains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_f4.hex_94.Def_OAIQ098G395
import Definitions.hex_96.hex_ab.Def_OAIQ098G636

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_LowBlock33_0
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
namespace hm33_0_0_3
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density0 j i k).mul (hk33_0_3 j i k))
end hm33_0_0_3
namespace hm33_0_0_4
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density0 j i k).mul (hk33_0_4 j i k))
end hm33_0_0_4
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_LowBlock36_0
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
namespace hm36_0_0_3
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density0 j i k).mul (hk36_0_3 j i k))
end hm36_0_0_3
namespace hm36_0_0_4
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density0 j i k).mul (hk36_0_4 j i k))
end hm36_0_0_4
end SharpPlanar.CachedData

end OAI
end


