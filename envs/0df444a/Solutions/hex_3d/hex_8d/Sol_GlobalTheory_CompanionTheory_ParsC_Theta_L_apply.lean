-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.Theta.L_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:37.94199+00:00
-- url     : https://prove2.me/submissions/3d23dfb4-2b89-422a-904d-7706784f8db3

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeColRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.Theta
namespace GlobalTheory.CompanionTheory.ParsC.Theta
theorem _root_.solution (y : V2) : L y = (col 0 y, 0) := rfl
end GlobalTheory.CompanionTheory.ParsC.Theta
