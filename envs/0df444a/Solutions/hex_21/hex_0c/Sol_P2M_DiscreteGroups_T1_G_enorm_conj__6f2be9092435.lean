-- Prove2me | solution 1 for P2M_DiscreteGroups_T1_G_enorm_conj__6f2be9092435
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:46:54.026172+00:00
-- url     : https://prove2.me/submissions/ec6118a8-f93d-4480-9e79-134fff173055

import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_59.hex_d5.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable (X : Ctx)
namespace DiscreteGroups.T1.G
theorem _root_.solution (a : ℂ) : ‖starRingEnd ℂ a‖ₑ = ‖a‖ₑ := by
  rw [← ofReal_norm_eq_enorm, Complex.norm_conj, ofReal_norm_eq_enorm]
end DiscreteGroups.T1.G
