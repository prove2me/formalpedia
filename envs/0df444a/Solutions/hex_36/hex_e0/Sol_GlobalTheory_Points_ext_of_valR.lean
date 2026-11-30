-- Prove2me | solution 1 for GlobalTheory.Points.ext_of_valR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:41:36.428503+00:00
-- url     : https://prove2.me/submissions/8f4d59e6-de61-4136-874b-8b4a5d2247ac

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {C : Type} [CommRing C] {X Y : Scheme.{0}}
namespace GlobalTheory.Points
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) {x y : Sp C ⟶ X} (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (hy : ⊤ ≤ y ⁻¹ᵁ U) (H : ∀ f, valR x U f = valR y U f) : x = y := by
  have : valMap x U hx = valMap y U hy := by
    ext f
    rw [← valR_eq, ← valR_eq, H]
  rw [← specMap_valMap_fromSpec hU x hx, this, specMap_valMap_fromSpec]
end GlobalTheory.Points
