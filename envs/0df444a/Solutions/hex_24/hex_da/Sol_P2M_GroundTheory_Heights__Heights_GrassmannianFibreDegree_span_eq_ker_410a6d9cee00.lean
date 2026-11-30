-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_span_eq_ker_410a6d9cee00
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:16.94944+00:00
-- url     : https://prove2.me/submissions/dfa1174f-6991-4458-80b0-075067e4bcb8

import Mathlib
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_27.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassLinesProj
import Definitions.hex_24.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ConservationDegreeFormOfExistence
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_07.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassFibreDegree
import Theorems.hex_d5.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_ker_red_0b1d28022722


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.GrassmannianFibreDegree
variable (n p : ℕ) [Fact p.Prime]
namespace GroundTheory.Heights₂.Heights.GrassmannianFibreDegree
theorem _root_.solution :
    (Ideal.span {C (p : ℤ)} : Ideal (MRing (plBlocks 1 1 n))) =
      RingHom.ker (Bridge.GeoNum.red (ι := plBlocks 1 1 n) p) :=
  (Bridge.GeoNum.ker_red p).symm
end GroundTheory.Heights₂.Heights.GrassmannianFibreDegree
