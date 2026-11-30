-- Prove2me | Definitions.hex_d4.hex_cc.Def_OAIQ098G1683
-- name    : OAIQ098G1683
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-09T19:24:39.791648+00:00
-- url     : https://prove2.me/theorems/d4ccd435-644b-4412-9d14-4c92ce9818aa
-- title:
--   Definitions bundle OAIQ098G1683 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1 declaration of OpenAI's Lean: 1 definition. The definitions and types are `OAI.SharpPlanar.halfTransform`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_RationalBounds`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/RationalBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G365` and `OAIQ098G1672` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.error_one_cap_g` and `OAI.SharpPlanar.error_two_cap_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_d0.hex_8f.Def_OAIQ098G365
import Definitions.hex_e2.hex_65.Def_OAIQ098G1672

section
-- module Solutions.OAIQ098_PP.PlanarPacking_RationalBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Rational Fourier envelopes

Explicit rational majorants control the direct and transformed spectral envelopes
at integral and half-integral radii.
-/

namespace SharpPlanar
open IntegerBasis
open scoped BigOperators
noncomputable def halfTransform (ell : ℕ) : ℝ :=
  ∑ j : Fin 6,densityCap j*halfCap j*(piUpper*zCap ⟨j.val,by omega⟩)^ell
end SharpPlanar

end OAI
end


