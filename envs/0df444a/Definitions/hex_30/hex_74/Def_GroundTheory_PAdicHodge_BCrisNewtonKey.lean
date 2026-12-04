-- Prove2me | Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
-- name    : GroundTheory_PAdicHodge_BCrisNewtonKey
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:11:22.370321+00:00
-- url     : https://prove2.me/theorems/30740235-a073-5f33-abf9-7795af5d7779
-- title:
--   BCris Newton Key
-- statement:
--   Definitions and structural lemmas for BCris Newton Key, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonKey.lean

import Mathlib
import Definitions.hex_68.hex_d7.Def_GroundTheory_PAdicHodge_BCrisNewtonValue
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
namespace ACris
open _root_.WittVector Laurent Polynomial WittTilt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
end ACris
end GroundTheory.PAdicHodge


