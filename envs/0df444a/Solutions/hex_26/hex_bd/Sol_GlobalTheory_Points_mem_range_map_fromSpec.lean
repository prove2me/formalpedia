-- Prove2me | solution 1 for GlobalTheory.Points.mem_range_map_fromSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:11:08.364879+00:00
-- url     : https://prove2.me/submissions/cd58982e-7a87-411a-934a-6f0fa823361c

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_3d.hex_c5.Thm_GlobalTheory_Points_PtsOver_range_map
import Theorems.hex_b4.hex_b9.Thm_GlobalTheory_Points_range_comp_of_isOpenImmersion
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {C : Type} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]
  {X S : Scheme.{0}}
omit [IsTopologicalRing C] [IsOpenUnits C] [TopologicalSpace C]
namespace GlobalTheory.Points
theorem _root_.solution (p : X ⟶ S) (s : Sp C ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) (x : PtsOver p s)
    (hx : x.1 (IsLocalRing.closedPoint C) ∈ U) :
    x ∈ Set.range (PtsOver.map (p := hU.fromSpec ≫ p) hU.fromSpec rfl s) := by
  rw [PtsOver.range_map, range_comp_of_isOpenImmersion, IsAffineOpen.opensRange_fromSpec]
  exact (le_preimage_iff x.1 U).2 hx
end GlobalTheory.Points
