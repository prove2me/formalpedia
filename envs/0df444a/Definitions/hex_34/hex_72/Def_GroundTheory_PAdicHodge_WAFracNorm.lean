-- Prove2me | Definitions.hex_34.hex_72.Def_GroundTheory_PAdicHodge_WAFracNorm
-- name    : GroundTheory_PAdicHodge_WAFracNorm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:29:11.904486+00:00
-- url     : https://prove2.me/theorems/34726643-3a7b-5c89-9d3b-3f05661ac08c
-- title:
--   WAFrac Norm
-- statement:
--   Definitions and structural lemmas for WAFrac Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracNorm.lean

import Mathlib
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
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
variable {G R F : Type*} [Group G] [CommRing R] [IsDomain R] [CommRing F]
end Abstract
variable {p : ℕ} [hp : Fact p.Prime]
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
end ACris
end GroundTheory.PAdicHodge


