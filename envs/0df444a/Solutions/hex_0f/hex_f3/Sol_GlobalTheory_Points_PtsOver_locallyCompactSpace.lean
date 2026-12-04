-- Prove2me | solution 1 for GlobalTheory.Points.PtsOver.locallyCompactSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:50:29.542979+00:00
-- url     : https://prove2.me/submissions/d0d94d42-520f-4454-9efb-3f25fa30b0e2

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_88.hex_7a.Thm_GlobalTheory_Points_Pts_locallyCompactSpace
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.Points
namespace PtsOver
theorem _root_.solution [T1Space C] [LocallyCompactSpace C] (p : X ⟶ S) [LocallyOfFiniteType p]
    (s : Sp C ⟶ S) : LocallyCompactSpace (PtsOver p s) :=
  have := Pts.locallyCompactSpace (pullback.snd p s)
  (PtsOver.baseChangeHomeomorph (IsPullback.of_hasPullback p s)).symm.isClosedEmbedding.locallyCompactSpace
end PtsOver
end GlobalTheory.Points
