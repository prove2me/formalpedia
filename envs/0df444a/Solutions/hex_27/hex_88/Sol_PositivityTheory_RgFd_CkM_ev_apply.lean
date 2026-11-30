-- Prove2me | solution 1 for PositivityTheory.RgFd.CkM.ev_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:10.566535+00:00
-- url     : https://prove2.me/submissions/049ec3c0-62ea-46af-a9b6-f39ff9ec8fab

import Definitions.hex_5e.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_c0.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTau
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_36.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CkModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgFd PositivityTheory.RgFd.CkM
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace PositivityTheory.RgFd.CkM
theorem _root_.solution {ε : Fin n → Bool} {m : Fin n → ℤ} (f : MV ε m) : ev ε m f = f.fn 1 := rfl
end PositivityTheory.RgFd.CkM
