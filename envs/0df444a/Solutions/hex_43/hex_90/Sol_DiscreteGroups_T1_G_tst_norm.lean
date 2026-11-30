-- Prove2me | solution 1 for DiscreteGroups.T1.G.tst_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:22.795015+00:00
-- url     : https://prove2.me/submissions/dfd2aad4-b3bc-4740-8207-ac12a024bdbe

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
theorem _root_.solution {φ : X.G → ℂ} (hφ : Tst φ) : Tst (fun w => ((‖φ w‖ : ℝ) : ℂ)) :=
  ⟨Complex.continuous_ofReal.comp hφ.1.norm,
    hφ.2.mono' (fun w hw => subset_tsupport _ (by simpa [Function.mem_support] using hw))⟩
end DiscreteGroups.T1.G
