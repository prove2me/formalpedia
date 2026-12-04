-- Prove2me | Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
-- name    : GroundTheory_PAdicHodge_FundamentalSeqBCris
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:07:14.277558+00:00
-- url     : https://prove2.me/theorems/bb4bad41-cde6-5381-8131-f8d9b062f87f
-- title:
--   Fundamental Seq BCris
-- statement:
--   Definitions and structural lemmas for Fundamental Seq BCris, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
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
section Abstract
variable {S R E D : Type*} [CommRing S] [CommRing R] [CommRing E] [CommRing D]
end Abstract
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
end ACris
end GroundTheory.PAdicHodge


