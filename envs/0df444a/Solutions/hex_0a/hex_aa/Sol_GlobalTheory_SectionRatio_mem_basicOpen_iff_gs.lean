-- Prove2me | solution 1 for GlobalTheory.SectionRatio.mem_basicOpen_iff_gs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:38:46.040346+00:00
-- url     : https://prove2.me/submissions/f75c094b-6349-47e6-a588-34e0f11d8f64

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemBasicOpenIffGs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SectionRatio
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
namespace GlobalTheory.SectionRatio
theorem _root_.solution {Y : Scheme.{0}} {U : Y.Opens} (f : Γ(Y, U)) (y : Y) (hy : y ∈ U) :
    y ∈ Y.basicOpen f ↔ IsUnit (gs (𝟙 Y) y U f) := by
  rw [gs_eq (𝟙 Y) y U hy f, Scheme.mem_basicOpen Y f y hy]
  exact Iff.rfl
end GlobalTheory.SectionRatio
