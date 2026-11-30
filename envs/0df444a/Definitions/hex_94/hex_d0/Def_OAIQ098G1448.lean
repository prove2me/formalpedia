-- Prove2me | Definitions.hex_94.hex_d0.Def_OAIQ098G1448
-- name    : OAIQ098G1448
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-07T19:16:37.196691+00:00
-- url     : https://prove2.me/theorems/94d08c12-59a7-4cc1-af4b-959fdf24e525
-- title:
--   Definitions bundle OAIQ098G1448 of the split of OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math) at commit 7ef5c0c, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 6 declarations of OpenAI's Lean: 6 definitions. The definitions and types are `OAI.SharpPlanar.CachedData.kernel81_0Expr`, `OAI.SharpPlanar.CachedData.kernel81_1Expr`, `OAI.SharpPlanar.CachedData.kernel84_0Expr`, `OAI.SharpPlanar.CachedData.kernel84_1Expr`, `OAI.SharpPlanar.CachedData.kernel85_0Expr`, `OAI.SharpPlanar.CachedData.kernel85_1Expr`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: [`PlanarPacking_Certificate_KernelValues90`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues90.lean).
--
--   **Imports.** It imports the bundles `OAIQ098G020` and `OAIQ098G1446` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI.SharpPlanar.CachedData.tm0_81_1.KContains_g`, `OAI.SharpPlanar.CachedData.tm1_81_1.KContains_g`, `OAI.SharpPlanar.Residual81.bound0_0_g`, `OAI.SharpPlanar.Residual81.bound0_1_g`, `OAI.SharpPlanar.Residual81.bound1_0_g`, `OAI.SharpPlanar.Residual81.bound1_1_g`, `OAI.SharpPlanar.Residual84.bound0_0_g`, `OAI.SharpPlanar.Residual84.bound0_1_g`, `OAI.SharpPlanar.Residual84.bound1_0_g`, `OAI.SharpPlanar.Residual84.bound1_1_g`, `OAI.SharpPlanar.Residual85.bound0_0_g`, `OAI.SharpPlanar.Residual85.bound0_1_g`, `OAI.SharpPlanar.Residual85.bound1_0_g` and `OAI.SharpPlanar.Residual85.bound1_1_g`.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 7ef5c0c

import Mathlib
import Definitions.hex_4e.hex_fe.Def_OAIQ098G020
import Definitions.hex_0f.hex_ff.Def_OAIQ098G1446

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_KernelValues90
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
noncomputable def kernel81_0Expr (j : Fin 6) (i k : Fin 16) : CBox := (gridRows j i k).lam.mul (trans81 j i k)
noncomputable def kernel81_1Expr (j : Fin 6) (i k : Fin 16) : CBox := ((gridRows j i k).lam.mul (trans81 j i k)).mul (piI.mul (gridRows j i k).z)
noncomputable def kernel84_0Expr (j : Fin 6) (i k : Fin 16) : CBox := (gridRows j i k).lam.mul (trans84 j i k)
noncomputable def kernel84_1Expr (j : Fin 6) (i k : Fin 16) : CBox := ((gridRows j i k).lam.mul (trans84 j i k)).mul (piI.mul (gridRows j i k).z)
noncomputable def kernel85_0Expr (j : Fin 6) (i k : Fin 16) : CBox := (gridRows j i k).lam.mul (trans85 j i k)
noncomputable def kernel85_1Expr (j : Fin 6) (i k : Fin 16) : CBox := ((gridRows j i k).lam.mul (trans85 j i k)).mul (piI.mul (gridRows j i k).z)
end SharpPlanar.CachedData

end OAI
end


