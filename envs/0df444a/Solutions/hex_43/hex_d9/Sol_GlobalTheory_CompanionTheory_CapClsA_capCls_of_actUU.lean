-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CapClsA.capCls_of_actUU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:04:50.030118+00:00
-- url     : https://prove2.me/submissions/b78d6341-8c3b-46a9-8328-1218dc1d11f4

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ThetaSelfH
import Definitions.hex_d4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondLeviFamily
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpowRightEqPow
import Definitions.hex_d1.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapPNeg
import Definitions.hex_9f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfand
import Definitions.hex_a9.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliClassificationOfAction
import Theorems.hex_0b.hex_cc.Thm_GlobalTheory_CompanionTheory_CapClsA_capOne_newton
import Theorems.hex_de.hex_d1.Thm_GlobalTheory_CompanionTheory_CapClsA_dualCap_newton
import Theorems.hex_9a.hex_98.Thm_GlobalTheory_CompanionTheory_CapClsProof_capCls_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapClsA
open GlobalTheory.CompanionTheory.PairMult
namespace GlobalTheory.CompanionTheory.CapClsA
theorem _root_.solution : PositivityTheory.RgBcC.RealD.ActUU → PositivityTheory.RgBcC.RealD.CapCls := fun hAct =>
  GlobalTheory.CompanionTheory.CapClsProof.capCls_of hAct capOne_newton dualCap_newton
end GlobalTheory.CompanionTheory.CapClsA
