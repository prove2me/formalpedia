-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_divSupp_265f512cfe39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:37:07.770545+00:00
-- url     : https://prove2.me/submissions/63557ce4-c268-4f77-ad42-ffac105baa04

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
theorem _root_.solution {P : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)}
    {f : ReciprocityTheory.ChartRestriction.G.Geo.MRing ι} {U : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)}
    (hU : U ∉ ReciprocityTheory.ChartRestriction.G.Geo.divSupp P f) : NumbersDVR.divCycle P f U = 0 := by
  unfold NumbersDVR.divCycle
  exact dif_neg hU
end GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
