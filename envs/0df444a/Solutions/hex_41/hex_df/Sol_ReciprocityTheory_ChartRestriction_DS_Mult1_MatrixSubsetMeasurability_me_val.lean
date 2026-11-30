-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability.me_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:20:10.022742+00:00
-- url     : https://prove2.me/submissions/df3b137d-9a9b-4da2-bed1-6a185ecc99b9

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_be.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoWA
import Theorems.hex_7f.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MatrixSubsetMeasurability_measurableSet_U

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
variable {k r : ℕ} {U : Set (Mat k r)}
variable {hU : IsClosedSubgroup U}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
theorem _root_.solution (hU : IsClosedSubgroup U) : MeasurableEmbedding (fun g : SG hU => g.1) := by
  exact MeasurableEmbedding.subtype_coe (measurableSet_U hU)
end ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
