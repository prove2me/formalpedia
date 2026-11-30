-- Prove2me | solution 1 for GlobalTheory.KZ.ValAt.isOpen_Hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:40:27.07292+00:00
-- url     : https://prove2.me/submissions/02d52700-1a18-4bfb-906f-9e2fa1f5a577

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_88.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceOverJLineOfUpperHalfPlanePoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.KZ
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ValAt
namespace GlobalTheory.KZ.ValAt
theorem _root_.solution : IsOpen Hs := isOpen_lt continuous_const Complex.continuous_im
end GlobalTheory.KZ.ValAt
