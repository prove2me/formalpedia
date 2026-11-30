-- Prove2me | solution 1 for PositivityTheory.RgBcC.RealD.adm_least_of_zero_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:18:17.131891+00:00
-- url     : https://prove2.me/submissions/c030ffcb-8077-43e7-93dc-6ceac93ff62c

import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_ef.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_DiracOfDiracZeroModule
import Theorems.hex_2d.hex_d3.Thm_PositivityTheory_RgBcC_RealD_IsCoreMod_toCoreMod0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open PositivityTheory.RgBcC.Real
variable {n : ℕ}
namespace PositivityTheory.RgBcC.RealD
theorem _root_.solution (h : AdmLeast0) : AdmLeast := fun n lam hlam V _ _ E1 E2 σ _ hc => h n lam hlam V E1 E2 σ hc.toCoreMod0
end PositivityTheory.RgBcC.RealD
