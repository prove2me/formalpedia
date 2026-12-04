-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN.Tq_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:54:28.312285+00:00
-- url     : https://prove2.me/submissions/dc455cf3-f7ff-4c92-ab9b-b7dfc6760f9e

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
import Theorems.hex_1b.hex_d9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_Tq_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7}
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
variable (X : RunN D)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
theorem _root_.solution : (X.Tq : ℝ) = (X.T : ℝ) + Dm D + 2 := by
  rw [X.Tq_eq]
  push_cast
  ring
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
