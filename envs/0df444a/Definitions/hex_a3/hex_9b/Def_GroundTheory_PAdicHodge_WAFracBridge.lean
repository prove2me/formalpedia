-- Prove2me | Definitions.hex_a3.hex_9b.Def_GroundTheory_PAdicHodge_WAFracBridge
-- name    : GroundTheory_PAdicHodge_WAFracBridge
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:19:54.86464+00:00
-- url     : https://prove2.me/theorems/a39bb8e1-b54c-5244-8570-55d18fe196a1
-- title:
--   WAFrac Bridge
-- statement:
--   Definitions and structural lemmas for WAFrac Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracBridge.lean

import Mathlib
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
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
end WABridge
end GroundTheory.PAdicHodge


