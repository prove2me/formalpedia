-- Prove2me | Definitions.hex_67.hex_2d.Def_OAIQ098G1662
-- name    : OAIQ098G1662
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T20:53:07.438212+00:00
-- url     : https://prove2.me/theorems/672ddede-b9e0-48ed-8f74-d1e82f99405a
-- title:
--   Definitions bundle OAIQ098G1662 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.Residual15.box0_1`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_Residual15`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Residual15.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G100`, `OAIQ098G1533` and `OAIQ098G1552` of this split.
--
--   **Imported by** (directly, in this split): the proof of `OAI.SharpPlanar.Residual15.bound0_1_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_df.hex_c1.Def_OAIQ098G100
import Definitions.hex_7b.hex_27.Def_OAIQ098G1533
import Definitions.hex_9e.hex_49.Def_OAIQ098G1552

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual15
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

namespace SharpPlanar.Residual15
open IntegerIntervals IntegerBasis Numerical CachedData
noncomputable def box0_1 : RBox := (RBox.rat (27049982) 10000000000).add ((tm1_15_1.realAnswer.add (((dBox 15).mul tm1_15_0.realAnswer).neg)).mul (qiBox 15))
end SharpPlanar.Residual15

end OAI
end


