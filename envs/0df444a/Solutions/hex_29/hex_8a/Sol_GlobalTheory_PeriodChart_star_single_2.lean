-- Prove2me | solution 2 for GlobalTheory.PeriodChart.star_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:04.160787+00:00
-- url     : https://prove2.me/submissions/95857bb5-56c2-43ee-9558-b8c36f5294cb

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PeriodChart
variable {g : ℕ}
theorem solution (k : Fin g) : star (Pi.single k (1 : ℂ) : Fin g → ℂ) = Pi.single k 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
