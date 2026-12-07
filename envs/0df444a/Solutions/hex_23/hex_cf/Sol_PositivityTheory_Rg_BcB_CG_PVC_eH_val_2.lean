-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.CG.PVC.eH_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:09:44.018787+00:00
-- url     : https://prove2.me/submissions/1d1745fa-2b0c-4d64-a657-1b5405bb5d82

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm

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
open PositivityTheory.RgTw (Mat G)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.PVC
variable {n : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PVC
theorem _root_.solution {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (X : nilrad W₁ W₂) :
    ((eH W₁ W₂ X : nilSub W₁ W₂) : G n).val = 1 + X.1 := rfl
end PositivityTheory.Rg.BcB.CG.PVC
