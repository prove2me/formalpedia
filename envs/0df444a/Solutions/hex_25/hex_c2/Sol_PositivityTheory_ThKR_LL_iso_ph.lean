-- Prove2me | solution 1 for PositivityTheory.ThKR.LL.iso_ph
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T06:26:36.534817+00:00
-- url     : https://prove2.me/submissions/34c37edd-dafc-4cde-9005-fd2b35d102f4

import Definitions.hex_98.hex_54.Def_Development_WeilBound_ThetaLifts_Reductions_HasDerivAtSchwartzToL2
import Definitions.hex_d5.hex_94.Def_Development_WeilBound_ThetaLifts_Reductions_IsoOfIntegral
import Theorems.hex_16.hex_a4.Thm_PositivityTheory_ThKR_LL_iso_of_integral
import Theorems.hex_69.hex_3c.Thm_PositivityTheory_ThKR_LL_ph_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil PositivityTheory.ThKF.E Filter Topology
open scoped Real RealInnerProductSpace FourierTransform
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.LL
variable {l : Type} [Fintype l]
namespace PositivityTheory.ThKR.LL
theorem _root_.solution (S : Eu l →L[ℝ] Eu l) : Iso (ph S) := iso_of_integral fun f => by
  simp only [ph_apply, norm_mul, norm_exp_ofReal_mul_I, one_mul]
end PositivityTheory.ThKR.LL
