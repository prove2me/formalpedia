-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA.haarSK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T14:34:06.135788+00:00
-- url     : https://prove2.me/submissions/4fe2c662-5878-4c8c-95b8-da46e2d27629

import Definitions.hex_03.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_L2BoundedOnSmooth
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_89.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SchurB
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
import Definitions.hex_ff.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_FrameBlockWMem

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
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA
theorem _root_.solution {U : Set (Mat k r)} {μ : Measure (Mt k r)} (h : IsHaarOn U μ) : Formalism.MainNotions.S.IsHaarOn U μ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, h1, h2⟩
  · haveI : IsFiniteMeasureOnCompacts μ := ⟨h4⟩
    infer_instance
  · assumption
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA
