-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.density0_r4_10_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T17:46:13.71703+00:00
-- url     : https://prove2.me/submissions/c4bf5c9a-c971-4438-bd1c-4cd180fdd258

import Mathlib
import Definitions.hex_72.hex_07.Def_OAIQ098G390
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity0Panel4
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
lemma density0_r4_10_eq_g_oai : ∀ k : Fin 16, density0Expr 4 10 k = density0_r4_10 k := by decide +kernel
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.density0_r4_10_eq_g_oai := @OAI.SharpPlanar.CachedData.density0_r4_10_eq_g_oai
