-- Prove2me | solution 1 for GlobalTheory.T.real_model_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:41:22.2706+00:00
-- url     : https://prove2.me/submissions/0b3eb210-074f-436f-a7f2-5114cd0dc176

import Mathlib
import Definitions.hex_fc.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealModelExists
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_b9.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealModelExistsStatement
import Theorems.hex_5d.hex_f5.Thm_GlobalTheory_CompanionTheory_ModelS_modelEx_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgBcC.RealD.ModelEx := by
  first | exact @GlobalTheory.CompanionTheory.ModelS.modelEx_main | exact GlobalTheory.CompanionTheory.ModelS.modelEx_main | (intros; apply GlobalTheory.CompanionTheory.ModelS.modelEx_main <;> assumption)
end _root_.GlobalTheory.T
