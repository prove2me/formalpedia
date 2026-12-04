-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.sigW_m_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:01:46.283526+00:00
-- url     : https://prove2.me/submissions/842a5a0b-ec60-4dc3-b4c8-40bf4ed3464c

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex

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
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
theorem _root_.solution (D : D7) : (D.R.sigW D.R.m).1 = D.R.r := rfl
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
