-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.normalizedGradient_phaseTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:51:45.537801+00:00
-- url     : https://prove2.me/submissions/22a698b3-b3c3-43eb-8cb0-e0fabd19fba2

import Definitions.hex_36.hex_a9.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Shapes
import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage4AboveTwoFinalTrial.semanticsPropDecidable
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k : ℕ) :
    normalizedGradient M D (phaseTwoObs p eps M D x0 oracle k) =
      (phaseTwoOracle p eps M D x0 oracle).gradient
        (dualQ p (etaD p eps M D) (nD p eps M D)
          (phaseTwoOracle p eps M D x0 oracle) k) := by rfl
end V7.Stage4AboveTwoFinalTrial
