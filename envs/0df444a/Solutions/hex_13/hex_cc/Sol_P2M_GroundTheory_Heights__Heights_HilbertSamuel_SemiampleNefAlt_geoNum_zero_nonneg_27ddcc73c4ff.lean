-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_geoNum_zero_nonneg_27ddcc73c4ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:39:38.945741+00:00
-- url     : https://prove2.me/submissions/8bb7e8e6-408b-4d38-9139-5db735d2db4b

import Mathlib
import Definitions.hex_44.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
theorem _root_.solution (V : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)) (a : Fin 0 → K → ℤ) :
    0 ≤ ReciprocityTheory.ChartRestriction.G.Geo.geoNum 0 V a := by
  unfold ReciprocityTheory.ChartRestriction.G.Geo.geoNum
  split_ifs
  · exact Int.natCast_nonneg _
  · exact le_rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
