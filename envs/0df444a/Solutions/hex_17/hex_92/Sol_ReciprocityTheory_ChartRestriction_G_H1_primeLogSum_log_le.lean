-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.primeLogSum_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:12:36.491721+00:00
-- url     : https://prove2.me/submissions/ae560dea-1f53-4b28-8e84-0ffcdcc8d652

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (p k : ℕ) (hp : 0 < p) (hk : p ≤ 2 ^ k) :
    Real.log (p : ℝ) ≤ (k : ℝ) * Real.log 2 := by
  have h1 : (0:ℝ) < p := by exact_mod_cast hp
  have h2 : (p:ℝ) ≤ (2:ℝ) ^ k := by exact_mod_cast hk
  calc Real.log (p : ℝ) ≤ Real.log ((2:ℝ) ^ k) := by
        first
        | exact Real.log_le_log h1 h2
        | exact Real.log_le_log_of_le h1 h2
    _ = (k : ℝ) * Real.log 2 := by
        first
        | exact Real.log_pow 2 k
        | exact Real.log_pow k 2
end ReciprocityTheory.ChartRestriction.G.H1
