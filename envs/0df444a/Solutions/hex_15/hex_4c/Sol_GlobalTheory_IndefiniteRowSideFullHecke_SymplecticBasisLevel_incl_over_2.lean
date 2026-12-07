-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.SymplecticBasisLevel.incl_over
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:59.484092+00:00
-- url     : https://prove2.me/submissions/c816801d-92b3-4d39-8883-3e346e1f08a1

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_PeriodMapPresentation
import Definitions.hex_48.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SymplecticBasisLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SymplecticBasisLevel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.PeriodMapPresentation
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem solution (l : Level H) : (KA l).val.toRingHom (baseKA l).ρ = H.rt0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
