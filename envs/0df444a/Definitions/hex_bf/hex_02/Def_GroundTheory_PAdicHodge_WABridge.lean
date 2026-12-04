-- Prove2me | Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
-- name    : GroundTheory_PAdicHodge_WABridge
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T19:15:34.602862+00:00
-- url     : https://prove2.me/theorems/bf026d15-ac18-521d-b291-3c658edf1c83
-- title:
--   WABridge
-- statement:
--   Definitions and structural lemmas for WABridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridge.lean

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
variable (p) in

def ainfToBCrisPlus : AInf ℂ_[p] p →+* BCrisPlus ℂ_[p] p :=
  (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p)).comp (algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p))
variable (p) in

abbrev pInv : BCrisPlus ℂ_[p] p := IsLocalization.Away.invSelf (p : ACris ℂ_[p] p)
end WABridge
end GroundTheory.PAdicHodge


