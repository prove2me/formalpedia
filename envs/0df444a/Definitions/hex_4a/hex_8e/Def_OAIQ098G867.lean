-- Prove2me | Definitions.hex_4a.hex_8e.Def_OAIQ098G867
-- name    : OAIQ098G867
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T22:29:12.718474+00:00
-- url     : https://prove2.me/theorems/4a8eac44-a912-4a82-8811-31cc81df5db2
-- title:
--   Definitions bundle OAIQ098G867 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 4 declarations of OpenAI's Lean: 4 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.hm15_1_1_6.chunk`, `OAI.SharpPlanar.CachedData.hm15_1_1_7.chunk`, `OAI.SharpPlanar.CachedData.hm16_1_1_6.chunk`, `OAI.SharpPlanar.CachedData.hm16_1_1_7.chunk`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_LowBlock15_10`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock15_10.lean), [`PlanarPacking_Certificate_LowBlock16_10`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock16_10.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G410` and `OAIQ098G510` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.Bernstein15.N0_left.t4_contains_g`, `OAI.SharpPlanar.Bernstein15.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein15.N0_right.t4_contains_g`, `OAI.SharpPlanar.Bernstein15.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein16.N0_left.t4_contains_g`, `OAI.SharpPlanar.Bernstein16.N0_right.t4_contains_g` and `OAI.SharpPlanar.CachedData.hm16_1_1_7.realContains_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_70.hex_df.Def_OAIQ098G410
import Definitions.hex_c9.hex_55.Def_OAIQ098G510

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_LowBlock15_10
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
namespace hm15_1_1_6
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density1 j i k).mul (hk15_1_6 j i k))
end hm15_1_1_6
namespace hm15_1_1_7
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density1 j i k).mul (hk15_1_7 j i k))
end hm15_1_1_7
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_LowBlock16_10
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
namespace hm16_1_1_6
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density1 j i k).mul (hk16_1_6 j i k))
end hm16_1_1_6
namespace hm16_1_1_7
noncomputable def chunk (j : Fin 6) (i : Fin 16) : CBox := finSum (fun k => (density1 j i k).mul (hk16_1_7 j i k))
end hm16_1_1_7
end SharpPlanar.CachedData

end OAI
end


