-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.radA_lt_radTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:21:58.956747+00:00
-- url     : https://prove2.me/submissions/22bb108e-baa6-4687-91ad-040832371744

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Theorems.hex_62.hex_8c.Thm_GroundTheory_PAdicHodge_WABridge_inv_p_lt_radTwo
import Theorems.hex_a0.hex_c8.Thm_GroundTheory_PAdicHodge_WABridge_radA_lt_inv_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution : radA p < radTwo p := radA_lt_inv_p.trans inv_p_lt_radTwo
end GroundTheory.PAdicHodge.WABridge
