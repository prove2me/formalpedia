-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.atomPoint6_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T04:38:04.206507+00:00
-- url     : https://prove2.me/submissions/59c7c99d-fd4b-4eaa-be15-f6c290a856fd

import Mathlib
import Definitions.hex_9b.hex_43.Def_OAIQ098G090
import Definitions.hex_2b.hex_c3.Def_OAIQ098G091
import Definitions.hex_51.hex_d0.Def_OAIQ098G093
import Definitions.hex_09.hex_b0.Def_OAIQ098G383
import Theorems.hex_03.hex_c7.Thm_OAI_SharpPlanar_IntegerIntervals_PointBox_calc_contains_g
import Theorems.hex_79.hex_8f.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_rat_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_AtomKernels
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
lemma atomPoint6_contains_g_oai : atomPoint6.Contains (6/6:ℝ) := by
  have ht : atomPoint6.t.Contains (6/6:ℝ) := by
    convert RBox.contains_rat_g 6 6 (by norm_num) using 1
    all_goals try with_reducible_and_instances rfl
    norm_num [atomPoint6]
    decide +kernel
  have he : PointBox.calc atomPoint6.t = atomPoint6 := by decide +kernel
  rw [← he]
  exact PointBox.calc_contains_g ht (by decide +kernel)
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.atomPoint6_contains_g_oai := @OAI.SharpPlanar.CachedData.atomPoint6_contains_g_oai
