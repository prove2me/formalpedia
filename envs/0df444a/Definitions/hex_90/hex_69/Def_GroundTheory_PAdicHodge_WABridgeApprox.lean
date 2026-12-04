-- Prove2me | Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
-- name    : GroundTheory_PAdicHodge_WABridgeApprox
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:44:30.453243+00:00
-- url     : https://prove2.me/theorems/9069b471-c6af-504b-89da-81a3e8b74089
-- title:
--   WABridge Approx
-- statement:
--   Definitions and structural lemmas for WABridge Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeApprox.lean

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
namespace GroundTheory.PAdicHodge
namespace WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable (p) in

def radTwo : Set.Ioo (0 : ℝ) 1 := (frob ℂ_[p] p).rootRadius (rhoMid p)
variable (p) in

def radC : Set.Ioo (0 : ℝ) 1 := (frob ℂ_[p] p).rootRadius (radTwo p)
end WABridge
end GroundTheory.PAdicHodge


